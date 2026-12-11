import Mathlib

def wishpool_target_prop : Prop :=
  let separated (n lowerParity : ℕ) (q : Nat.Partition n) : Prop :=
    ∀ a ∈ q.parts, ∀ b ∈ q.parts,
      a % 2 = lowerParity → b % 2 = 1 - lowerParity → a < b
  let count (n lowerParity : ℕ) : ℕ :=
    Nat.card {q : Nat.Partition n //
      separated n lowerParity q ∧
        (q.parts.filter (fun part => part % 2 = 0)).Nodup}
  ∀ n : ℕ, (n = 23 ∨ 25 ≤ n) → 2 * count n 0 < count n 1
