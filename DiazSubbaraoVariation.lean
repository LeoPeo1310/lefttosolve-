import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Díaz–Dujella–Luca Variation of Subbarao's Congruence

We formalize the open problem of whether `n = 8` and `n = 9` are the only composite
positive integers satisfying
$$n \, \varphi(n) \equiv 2 \pmod{\sigma(n)},$$
where $\varphi$ is Euler's totient function (`Nat.totient`) and $\sigma = \sigma_1$
is the sum of positive divisors function (`ArithmeticFunction.sigma 1`).

## References
- M. Díaz, *Two variations of Subbarao's problem*, Preprint, 2010.
- A. Dujella, F. Luca, *On a variation of a congruence of Subbarao*,
  J. Aust. Math. Soc. **93** (2012), 85–90.
  https://doi.org/10.1017/S1446788712000614
- S. Bujačić, *A variation of a congruence of Subbarao for $n = 2^\alpha 5^\beta$*,
  Period. Math. Hung. **75** (2017), 66–79.
  https://arxiv.org/abs/1607.01258
-/

namespace DiazSubbarao

/-- The Díaz–Subbarao congruence condition: `n * φ(n) ≡ 2 [MOD σ₁(n)]`. -/
def SatisfiesCongruence (n : ℕ) : Prop :=
  n * Nat.totient n ≡ 2 [MOD ArithmeticFunction.sigma 1 n]

/-- Helper: for any prime `p`, `σ₁(p) = p + 1`. -/
private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp [add_comm]

/-- Sanity check: every prime `p` satisfies `p * φ(p) ≡ 2 [MOD σ₁(p)]`. -/
theorem prime_satisfies {p : ℕ} (hp : p.Prime) : SatisfiesCongruence p := by
  unfold SatisfiesCongruence
  rw [Nat.totient_prime hp, sigma_one_prime hp]
  have hp2 : 2 ≤ p := hp.two_le
  have h : p * (p - 1) = (p + 1) * (p - 2) + 2 := by
    zify [hp2, show 1 ≤ p by omega]
    ring
  rw [h, Nat.ModEq]
  simp [Nat.add_mod, Nat.mul_mod_right]

/-- Sanity check: `n = 1` satisfies the congruence (`1 * 1 ≡ 2 [MOD 1]`). -/
theorem one_satisfies : SatisfiesCongruence 1 := by
  unfold SatisfiesCongruence
  rw [ArithmeticFunction.sigma_apply]
  decide

/-- Sanity check: `n = 8` is a composite solution (`8 * 4 = 32 ≡ 2 [MOD 15]`). -/
theorem eight_satisfies : SatisfiesCongruence 8 := by
  unfold SatisfiesCongruence
  rw [ArithmeticFunction.sigma_apply]
  decide

/-- Sanity check: `n = 9` is a composite solution (`9 * 6 = 54 ≡ 2 [MOD 13]`). -/
theorem nine_satisfies : SatisfiesCongruence 9 := by
  unfold SatisfiesCongruence
  rw [ArithmeticFunction.sigma_apply]
  decide

/-- **Open Problem (Díaz 2010; Dujella–Luca 2012):**
Are `n = 8` and `n = 9` the only composite positive integers satisfying
`n * φ(n) ≡ 2 [MOD σ₁(n)]`? -/
theorem no_composite_solution_gt_nine :
    ∀ n : ℕ, 1 < n → ¬ n.Prime → SatisfiesCongruence n → n = 8 ∨ n = 9 := by
  sorry

end DiazSubbarao
