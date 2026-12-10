import Target

/-!
For a square matrix `A` of size `n` with `‖A‖_F ^ 2 = n`, the eigenvalues `λ i ≥ 0` of `Aᴴ A` sum to
`trace (Aᴴ A) = n` and multiply to `det (Aᴴ A) = |det A| ^ 2`. Since `log x ≤ x - 1`, with equality
only at `x = 1`, their product is at most one, so `|det A| ≤ 1`, and `|det A| = 1` forces every
eigenvalue to be one, hence `Aᴴ A = 1` by the spectral theorem.

The product `M_m ⋯ M_1` is unitary, so the product of the `|det M_j|` is one. Each factor is at most
one, so each equals one, and every `M_j` is unitary.
-/

open Matrix

/-- Nonnegative reals with sum `n` have product at most one, and the product is one only when
every term is one. -/
theorem NormDetProof.prod_le_one_of_sum {n : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hs : ∑ i, l i = n) : ∏ i, l i ≤ 1 ∧ (∏ i, l i = 1 → ∀ i, l i = 1) := by
  by_cases hz : ∃ i, l i = 0
  · obtain ⟨i, hi⟩ := hz
    have h0 : ∏ j, l j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h0]
    exact ⟨zero_le_one, fun h => absurd h zero_ne_one⟩
  · push_neg at hz
    have hpos : ∀ i, 0 < l i := fun i => lt_of_le_of_ne (hl i) (Ne.symm (hz i))
    have hlog : Real.log (∏ i, l i) = ∑ i, Real.log (l i) :=
      Real.log_prod fun i _ => (hpos i).ne'
    have hsub : ∑ i, (l i - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hs]
      simp
    have hle : ∑ i, Real.log (l i) ≤ ∑ i, (l i - 1) :=
      Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hpos i)
    refine ⟨?_, fun h1 i => ?_⟩
    · by_contra hgt
      push_neg at hgt
      have := Real.log_pos hgt
      linarith
    · by_contra hne
      have hlt : ∑ j, Real.log (l j) < ∑ j, (l j - 1) :=
        Finset.sum_lt_sum (fun j _ => Real.log_le_sub_one_of_pos (hpos j))
          ⟨i, Finset.mem_univ i, Real.log_lt_sub_one_of_pos (hpos i) hne⟩
      rw [← hlog, h1, Real.log_one, hsub] at hlt
      exact lt_irrefl 0 hlt

theorem NormDetProof.trace_conjTranspose_mul_self_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ k, ‖A i k‖ ^ 2 : ℝ) : ℂ) := by
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul']
  rfl

theorem NormDetProof.det_conjTranspose_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ * A).det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.ofReal_pow, ← Complex.conj_mul']
  rfl

open scoped ComplexOrder in
/-- A matrix with squared Frobenius norm `n` has `|det| ≤ 1`, and it is unitary when `|det| = 1`. -/
theorem NormDetProof.key {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∑ i, ∑ k, ‖A i k‖ ^ 2 = (n : ℝ)) :
    ‖A.det‖ ≤ 1 ∧ (‖A.det‖ = 1 → A ∈ Matrix.unitaryGroup (Fin n) ℂ) := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self A
  have hH : (Aᴴ * A).IsHermitian := hP.isHermitian
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hP.eigenvalues_nonneg i
  have hsum : ∑ i, hH.eigenvalues i = (n : ℝ) := by
    have h1 := hH.trace_eq_sum_eigenvalues
    rw [trace_conjTranspose_mul_self_eq, hA] at h1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    exact h1.symm
  have hprod : ∏ i, hH.eigenvalues i = ‖A.det‖ ^ 2 := by
    have h2 := hH.det_eq_prod_eigenvalues
    rw [det_conjTranspose_mul_self] at h2
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    exact h2.symm
  obtain ⟨hle, heq⟩ := prod_le_one_of_sum _ hnn hsum
  rw [hprod] at hle heq
  refine ⟨by nlinarith [norm_nonneg A.det], fun h1 => ?_⟩
  have hev : ∀ i, hH.eigenvalues i = 1 := heq (by simp [h1])
  have hd : (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℂ) = fun _ => 1 := by
    funext i
    simp [hev i]
  have hone : Aᴴ * A = 1 := by
    rw [hH.spectral_theorem, hd, Matrix.diagonal_one, map_one]
  exact Matrix.mem_unitaryGroup_iff'.mpr hone

theorem wishpool_solution : wishpool_target_prop := by
  intro n m M hM hP j
  have hdet : ∀ i, ‖(M i).det‖ ≤ 1 := fun i => (NormDetProof.key (M i) (hM i)).1
  have hprod : ((List.ofFn M).reverse.prod).det = ∏ i, (M i).det := by
    have h := map_list_prod (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) ℂ →* ℂ)
      (List.ofFn M).reverse
    rw [Matrix.coe_detMonoidHom] at h
    rw [h, List.map_reverse]
    first
      | rw [List.prod_reverse]
      | rw [(List.reverse_perm _).prod_eq]
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  have hunit : ‖((List.ofFn M).reverse.prod).det‖ = 1 := by
    have hU := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp hP)
    rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose] at hU
    have h2 : ((‖((List.ofFn M).reverse.prod).det‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul']
      exact hU
    have h3 : ‖((List.ofFn M).reverse.prod).det‖ ^ 2 = 1 := by exact_mod_cast h2
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h3, one_pow])
  rw [hprod, norm_prod] at hunit
  have hj1 : ‖(M j).det‖ = 1 := by
    apply le_antisymm (hdet j)
    have hrest : ∏ i ∈ Finset.univ.erase j, ‖(M i).det‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hdet i)
    have hsplit : ‖(M j).det‖ * ∏ i ∈ Finset.univ.erase j, ‖(M i).det‖ = ∏ i, ‖(M i).det‖ :=
      Finset.mul_prod_erase Finset.univ (fun i => ‖(M i).det‖) (Finset.mem_univ j)
    rw [hunit] at hsplit
    nlinarith [mul_le_mul_of_nonneg_left hrest (norm_nonneg (M j).det)]
  exact (NormDetProof.key (M j) (hM j)).2 hj1
