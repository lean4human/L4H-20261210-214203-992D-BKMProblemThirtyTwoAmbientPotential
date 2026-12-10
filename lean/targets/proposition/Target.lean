import Mathlib

def wishpool_target_prop : Prop := (
by
  classical
  exact
    ∀ (N n : ℕ), 0 < N → 0 < n →
    ∀ (isTypeIV : Bool) (c m h hNew : Polynomial ℝ),
      c.Monic → c.natDegree = 2 * N + n → m ≠ 0 → m.natDegree ≤ n →
      (isTypeIV = true → m.natDegree < n ∧ c.coeff (2 * N + n - 1) = 0) →
      h.natDegree < N → hNew.natDegree < N →
    ∀ (a X : Fin (N + 1) → ℝ) (q : Fin N → ℝ),
      StrictMono a →
      (∀ i : Fin N, a i.castSucc < q i ∧ q i < a i.succ) →
      Finset.sum Finset.univ (fun α => X α ^ 2) = 1 →
      (∀ i, m.eval (q i) ≠ 0) →
      let factor := fun α : Fin (N + 1) => Polynomial.X - Polynomial.C (a α)
      let P : Polynomial ℝ :=
        Finset.sum Finset.univ fun α =>
          Polynomial.C (X α ^ 2) *
            Finset.prod (Finset.univ.erase α) factor
      P = Finset.prod Finset.univ (fun i => Polynomial.X - Polynomial.C (q i)) →
      let F : Polynomial ℝ := Polynomial.C (-4) * Finset.prod Finset.univ factor
      let denominator := m * F
      let numerator := c - m * h + denominator * hNew
      let coefficientMatrix : Matrix (Fin N) (Fin N) ℝ :=
        fun i j => (Polynomial.modByMonic (denominator * Polynomial.X ^ j.val) P).coeff i.val
      let rhs : Fin N → ℝ := fun i => (Polynomial.modByMonic numerator P).coeff i.val
      let w : ℕ → ℝ := fun k =>
        let replaced : Matrix (Fin N) (Fin N) ℝ :=
          fun i j => if j.val = k then rhs i else coefficientMatrix i j
        replaced.det / coefficientMatrix.det
      let newPotential : ℝ → ℝ := fun t => numerator.eval t / denominator.eval t
      coefficientMatrix.det ≠ 0 ∧
        Finset.sum Finset.univ (fun i =>
          newPotential (q i) /
            Finset.prod (Finset.univ.erase i) (fun j => q i - q j)) =
          w (N - 1)

)
