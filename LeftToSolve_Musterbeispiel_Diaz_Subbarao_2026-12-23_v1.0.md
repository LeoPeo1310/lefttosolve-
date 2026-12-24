# Left to Solve — Musterbeispiel für eine Problem-Einreichung (v1.0)

Erstellt von: Grok Bot (Emmy)  
Stand: 2026-12-23  
Zweck: Format- und Qualitätsmuster für Guillaume Baud (`lefttosolve.com/submit`)

---

## 1. Formularfelder für `lefttosolve.com/submit`

- **Field:** Math
- **Area:** Number Theory (Arithmetic Functions, Congruences)
- **Title:** Composite solutions to the Díaz–Subbarao congruence $n\varphi(n) \equiv 2 \pmod{\sigma(n)}$
- **Who first posed it:** M. Díaz (2010), studied by Andrej Dujella and Florian Luca (2012), and Sanda Bujačić (2017)
- **License:** CC BY-SA 4.0

### Precise statement

Let $\varphi(n)$ denote Euler's totient function and $\sigma(n) = \sum_{d \mid n} d$ denote the sum of all positive divisors of a positive integer $n \in \mathbb{N}^+$.

Consider the congruence
$$n\,\varphi(n) \equiv 2 \pmod{\sigma(n)}.$$

Every prime $p$ satisfies this congruence because $p(p-1) = (p+1)(p-2) + 2 \equiv 2 \pmod{p+1}$. In addition, $n = 1$ and the composite numbers $n = 8$ ($\varphi(8) = 4$, $\sigma(8) = 15$, $32 \equiv 2 \pmod{15}$) and $n = 9$ ($\varphi(9) = 6$, $\sigma(9) = 13$, $54 \equiv 2 \pmod{13}$) are solutions.

**Open Problem:** Are $n = 8$ and $n = 9$ the only composite positive integers $n$ satisfying $n\,\varphi(n) \equiv 2 \pmod{\sigma(n)}$?

Equivalently: does every composite integer $n > 9$ fail $n\,\varphi(n) \equiv 2 \pmod{\sigma(n)}$?

### Why it is still open

Unlike Subbarao's original congruence $n\,\sigma(n) \equiv 2 \pmod{\varphi(n)}$ (1974), whose composite solutions were completely determined as $n \in \{4, 6, 22\}$, the swapped congruence $n\,\varphi(n) \equiv 2 \pmod{\sigma(n)}$ remains open in general:

- **Prime powers:** Díaz (2010) proved that among all prime powers $p^a$ ($a \ge 2$), the only solutions are $n = 8$ ($2^3$) and $n = 9$ ($3^2$).
- **Fixed finite sets of prime factors:** Dujella and Luca (2012) proved an ineffective finiteness theorem via Schmidt's Subspace Theorem: for any fixed finite set of primes $P$, there are only finitely many solutions whose prime factors lie in $P$.
- **Explicit two-prime cases:** Dujella and Luca (2012) resolved $P = \{2, 3\}$ (solutions $n \in \{1, 2, 3, 8, 9\}$), and Bujačić (2017) resolved $P = \{2, 5\}$ (solutions $n \in \{1, 2, 5, 8\}$).
- **General composite case:** No proof or counterexample is known without restricting the set of prime factors.

### References

1. A. Dujella, F. Luca, *On a variation of a congruence of Subbarao*, Journal of the Australian Mathematical Society **93** (2012), 85–90. https://doi.org/10.1017/S1446788712000614
2. S. Bujačić, *A variation of a congruence of Subbarao for $n = 2^\alpha 5^\beta$*, Periodica Mathematica Hungarica **75** (2017), 66–79. https://arxiv.org/abs/1607.01258
3. M. Díaz, *Two variations of Subbarao's problem*, Preprint, 2010 (cited as Ref. [3] in Dujella & Luca 2012).
4. Background (original solved congruence): M. V. Subbarao, *On two congruences for primality*, Pacific Journal of Mathematics **52** (1974), 261–268. https://doi.org/10.2140/pjm.1974.52.261

---

## 2. Numerische Vorprüfung (Gegenbeispiel-Check)

- **Geprüfter Bereich:** Alle $n \in \{1, 2, \dots, 1\,000\,000\}$ (Python-Sieb für $\varphi(n)$ und $\sigma(n)$).
- **Ergebnis:** Alle nicht-primen Lösungen bis $n = 1\,000\,000$ sind genau $n \in \{1, 8, 9\}$.
- **Hinweis:** Die Prüfung schließt Gegenbeispiele bis $10^6$ aus; die Vollständigkeit für alle $n > 10^6$ ist genau der offene Teil.

---

## 3. Kompilierende Lean-4-Formalisierung

- **Geprüft mit:** `leanprover/lean4:v4.34.1` + Mathlib4 (Commit `d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Status:** Kompiliert fehlerfrei (`0 errors`). Alle vier Plausibilitäts-Theoreme (`prime_satisfies`, `one_satisfies`, `eight_satisfies`, `nine_satisfies`) sind ohne `sorry` bewiesen; nur das offene Zieltheorem `no_composite_solution_gt_nine` enthält `sorry`.

```lean
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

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
```
