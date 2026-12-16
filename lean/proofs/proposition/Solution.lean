import Target
import BkmPotential

open Polynomial BkmPotential

theorem wishpool_solution : wishpool_target_prop := by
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
