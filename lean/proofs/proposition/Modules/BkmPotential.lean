import Target

namespace BkmPotential

open Polynomial Matrix

private theorem eval_fin {N : ℕ} {f : Polynomial ℝ} (h : f.degree < N) (x : ℝ) :
    ∑ i : Fin N, x ^ i.val * f.coeff i.val = f.eval x := by
  classical
  calc
    _ = (∑ i : Fin N, monomial i.val (f.coeff i.val)).eval x := by
      simp [eval_finsetSum, mul_comm]
    _ = f.eval x := by
      have hs : (∑ i : Fin N, monomial i.val (f.coeff i.val)) = f :=
        (Polynomial.sum_fin (fun k a => monomial k a) (by simp) h).trans (sum_monomial_eq f)
      rw [hs]

private theorem ambient_formula {N : ℕ} (hN : 0 < N) (q : Fin N → ℝ)
    (hq : Function.Injective q) (P D B : Polynomial ℝ)
    (hP : P = ∏ i : Fin N, (X - C (q i))) (hD : ∀ i, D.eval (q i) ≠ 0) :
    let M : Matrix (Fin N) (Fin N) ℝ :=
      fun i j => (modByMonic (D * X ^ j.val) P).coeff i.val
    let b : Fin N → ℝ := fun i => (modByMonic B P).coeff i.val
    M.det ≠ 0 ∧
    (∑ i : Fin N, (B.eval (q i) / D.eval (q i)) /
      ∏ j ∈ Finset.univ.erase i, (q i - q j)) =
      Matrix.det (fun i j : Fin N => if j.val = N - 1 then b i else M i j) /
        M.det := by
  classical
  dsimp only
  let M : Matrix (Fin N) (Fin N) ℝ :=
    fun i j => (modByMonic (D * X ^ j.val) P).coeff i.val
  let b : Fin N → ℝ := fun i => (modByMonic B P).coeff i.val
  let V := Matrix.vandermonde q
  let E := Matrix.diagonal (fun i => D.eval (q i))
  have hmonic : P.Monic := hP ▸ monic_prod_X_sub_C q Finset.univ
  have hdegree : P.degree = N := by
    rw [degree_eq_natDegree hmonic.ne_zero, hP, natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hroot (i : Fin N) : P.eval (q i) = 0 := by
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have heval (p : Polynomial ℝ) (i : Fin N) :
      (p %ₘ P).eval (q i) = p.eval (q i) := by
    simpa only [Polynomial.eval₂_id] using
      (eval₂_modByMonic_eq_self_of_root (f := RingHom.id ℝ) (p := p) (q := P)
        (by simpa only [Polynomial.eval₂_id] using hroot i))
  have hrem (p : Polynomial ℝ) : (p %ₘ P).degree < N := by
    rw [← hdegree]
    exact degree_modByMonic_lt p hmonic
  have hmat : V * M = E * V := by
    ext i j
    change (∑ k : Fin N, (q i)^k.val * (modByMonic (D*X^j.val) P).coeff k.val) =
      (E * V) i j
    rw [eval_fin (hrem _), heval, Matrix.diagonal_mul]
    simp [V, Matrix.vandermonde]
  have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hq
  have hE : E.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i
  have hMd : M.det ≠ 0 := by
    have h := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul] at h
    intro hz
    rw [hz, mul_zero] at h
    exact mul_ne_zero hE hV h.symm
  let v (i : Fin N) := B.eval (q i) / D.eval (q i)
  have hinj : Set.InjOn q (Finset.univ : Finset (Fin N)) := hq.injOn
  let f := Lagrange.interpolate Finset.univ q v
  have hf : f.degree < N := by
    simpa [f] using Lagrange.degree_interpolate_lt v hinj
  let x (i : Fin N) := f.coeff i.val
  have hVx (i : Fin N) : (V *ᵥ x) i = v i := by
    change (∑ k : Fin N, (q i)^k.val * f.coeff k.val) = _
    rw [eval_fin hf]
    exact Lagrange.eval_interpolate_at_node v hinj (Finset.mem_univ i)
  have hMx : M *ᵥ x = b := by
    apply Matrix.mulVec_injective_of_det_ne_zero hV
    rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]
    change (diagonal (fun i => D.eval (q i)) *ᵥ (V *ᵥ x)) = _
    ext i
    rw [Matrix.mulVec_diagonal, hVx]
    change D.eval (q i) * (B.eval (q i) / D.eval (q i)) =
      ∑ k : Fin N, (q i)^k.val * (B %ₘ P).coeff k.val
    rw [eval_fin (hrem B), heval]
    field_simp [hD i]
  let last : Fin N := ⟨N-1, by omega⟩
  have hcVec : M.cramer b = M.det • x := by
    apply Matrix.mulVec_injective_of_det_ne_zero hMd
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hMx]
  have hc := congrFun hcVec last
  rw [Matrix.cramer_apply] at hc
  change (M.updateCol last b).det = M.det * f.coeff (N-1) at hc
  have hcol : (fun i j : Fin N => if j.val = N-1 then b i else M i j :
      Matrix (Fin N) (Fin N) ℝ) = M.updateCol last b := by
    ext i j
    simp [Matrix.updateCol_apply, ← Fin.val_inj, last]
  refine ⟨hMd, ?_⟩
  change _ = Matrix.det (fun i j : Fin N => if j.val = N-1 then b i else M i j) / M.det
  rw [hcol, hc, mul_div_cancel_left₀ _ hMd]
  change _ = (Lagrange.interpolate Finset.univ q v).coeff (N-1)
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_C_mul]
  have hnat : (Lagrange.basis Finset.univ q i).natDegree = N - 1 := by
    simpa using Lagrange.natDegree_basis hinj hi
  rw [← hnat, coeff_natDegree, Lagrange.leadingCoeff_basis hinj hi, div_eq_mul_inv]

theorem spherical_potential : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro N n hN _ isTypeIV c m h hNew _ _ _ _ _ _ _ a x q ha hq _ hm
  let F : Polynomial ℝ := C (-4) * ∏ α : Fin (N+1), (X - C (a α))
  let P : Polynomial ℝ :=
    ∑ α : Fin (N+1), C (x α ^ 2) *
      ∏ β ∈ Finset.univ.erase α, (X - C (a β))
  change P = (∏ i : Fin N, (X - C (q i))) → _
  intro hP
  have hmono : StrictMono q := by
    intro i j hij
    have hsep : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    exact (hq i).2.trans_le (ha.monotone hsep) |>.trans (hq j).1
  have hF (i : Fin N) : F.eval (q i) ≠ 0 := by
    simp only [F, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr ?_)
    intro α _
    apply sub_ne_zero.mpr
    rcases le_or_gt α.val i.val with hle | hgt
    · exact ne_of_gt ((ha.monotone (show α ≤ i.castSucc from hle)).trans_lt (hq i).1)
    · exact ne_of_lt ((hq i).2.trans_le (ha.monotone (show i.succ ≤ α from hgt)))
  have hD (i : Fin N) : (m * F).eval (q i) ≠ 0 := by
    rw [eval_mul]
    exact mul_ne_zero (hm i) (hF i)
  exact ambient_formula hN q hmono.injective P (m * F) (c - m*h + (m*F)*hNew) hP hD

end BkmPotential
