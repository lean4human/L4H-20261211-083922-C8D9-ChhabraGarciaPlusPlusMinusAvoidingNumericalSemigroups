import Mathlib

def wishpool_target_prop : Prop :=
  ∀ S : Set ℕ,
    (0 ∈ S ∧
      (∀ x y : ℕ, x ∈ S → y ∈ S → x + y ∈ S) ∧
      (∃ c : ℕ, ∀ n : ℕ, c ≤ n → n ∈ S) ∧
      (∀ n : ℕ, n ∈ S → n + 1 ∈ S → n + 2 ∈ S)) ↔
    ∃! parameters : (Σ k : ℕ, Fin (k + 1) → ℕ),
      let m := parameters.1 + 1
      let b := fun n : ℕ =>
        parameters.2 ⟨n % m, Nat.mod_lt n (Nat.zero_lt_succ parameters.1)⟩
      let w := fun r : ℕ => m * b r + r
      let e := fun r : ℕ => m * max (b r) (b (r + 1) - (r + 1) / m) + r
      b 0 = 0 ∧
        (∀ r : ℕ, 0 < r → r < m → 0 < b r) ∧
        (∀ r s : ℕ, r < m → s < m → b (r + s) ≤ b r + b s + (r + s) / m) ∧
        (∀ r s : ℕ, r < m → s < m → w s + 1 ≤ m + e r) ∧
        (∀ n : ℕ, n ∈ S ↔ b n ≤ n / m)
