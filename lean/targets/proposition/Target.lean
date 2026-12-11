import Mathlib

open Polynomial

-- Source definition (eq:polynomial): a_n(t) = ∑_{k=0}^{⌊n/2⌋} binom(n,2k) k! t^{n-2k}
noncomputable def aPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    C ((Nat.choose n (2 * k) * Nat.factorial k : ℕ) : ℚ) * X ^ (n - 2 * k)

-- Source Corollary (cor:triangle): T(n,j) = binom(n,j) ((n-j)/2)! if n-j even, 0 if odd
-- (for 0 ≤ j ≤ n; we set T(n,j) = 0 for j > n, outside the array).
def triT (n j : ℕ) : ℚ :=
  if j ≤ n ∧ Even (n - j) then ((Nat.choose n j * Nat.factorial ((n - j) / 2) : ℕ) : ℚ) else 0

-- Source (eq:egf): B(z) = ∑_{k≥0} k! z^{2k} / (2k)!, as a formal power series.
noncomputable def Bser : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if Even m then (Nat.factorial (m / 2) : ℚ) / (Nat.factorial m : ℚ) else 0

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), C (triT n j) * X ^ j = aPoly n) ∧
  (∀ j : ℕ,
    PowerSeries.mk (fun n => triT n j / (Nat.factorial n : ℚ)) =
      PowerSeries.C (1 / (Nat.factorial j : ℚ)) * PowerSeries.X ^ j * Bser)
