import Mathlib

def elementarySymmetricParts (k : ℕ) (parts : Multiset ℕ) : Multiset ℕ :=
  (Multiset.powersetCard k parts).map fun factors => factors.prod

def regularSymmetricImages (p k n : ℕ) : Set (Multiset ℕ) :=
  {image | (∀ a ∈ image, ¬ p ∣ a) ∧
    ∃ parts : Multiset ℕ, (∀ a ∈ parts, 0 < a) ∧ parts.sum = n ∧
      k ≤ parts.card ∧ elementarySymmetricParts k parts = image}

def wishpool_target_prop : Prop :=
  ∀ (p n : ℕ), Nat.Prime p →
    ((regularSymmetricImages p 1 n).ncard : ℤ) -
      ((regularSymmetricImages p 2 n).ncard : ℤ) =
        if p ∣ n then 0 else 1
