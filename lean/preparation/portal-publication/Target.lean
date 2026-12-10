import Mathlib

open scoped BigOperators

noncomputable def l4hBoxPolynomial (m n : ℕ) : Polynomial ℂ := by
  classical
  exact (Finset.univ.filter (fun parts : Fin m → Fin (n + 1) => Antitone parts)).sum
    (fun parts => ∏ i : Fin m, (Polynomial.X + Polynomial.C ((parts i).val : ℂ)))

def wishpool_target_prop : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m n : ℕ), 0 < m → 0 < n → ∀ z : ℂ,
      (l4hBoxPolynomial m n).eval z = 0 →
      |z.im| ≤ C * (m : ℝ) * Real.sqrt (n : ℝ)
