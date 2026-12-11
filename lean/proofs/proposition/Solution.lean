import Target

private def numerical (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ x y : ℕ, x ∈ S → y ∈ S → x + y ∈ S) ∧
    (∃ c : ℕ, ∀ n : ℕ, c ≤ n → n ∈ S) ∧
    (∀ n : ℕ, n ∈ S → n + 1 ∈ S → n + 2 ∈ S)

private def threshold (p : Σ k : ℕ, Fin (k + 1) → ℕ) (n : ℕ) : ℕ :=
  p.2 ⟨n % (p.1 + 1), Nat.mod_lt n (Nat.zero_lt_succ p.1)⟩

private def admissible (S : Set ℕ) (p : Σ k : ℕ, Fin (k + 1) → ℕ) : Prop :=
  let m := p.1 + 1
  let b := threshold p
  let w := fun r : ℕ => m * b r + r
  let e := fun r : ℕ => m * max (b r) (b (r + 1) - (r + 1) / m) + r
  b 0 = 0 ∧
    (∀ r : ℕ, 0 < r → r < m → 0 < b r) ∧
    (∀ r s : ℕ, r < m → s < m → b (r + s) ≤ b r + b s + (r + s) / m) ∧
    (∀ r s : ℕ, r < m → s < m → w s + 1 ≤ m + e r) ∧
    (∀ n : ℕ, n ∈ S ↔ b n ≤ n / m)

private lemma threshold_shift (p : Σ k : ℕ, Fin (k + 1) → ℕ) (q r : ℕ) :
    threshold p ((p.1 + 1) * q + r) = threshold p r := by
  simp [threshold]

private lemma slice_mem {S : Set ℕ} {p : Σ k : ℕ, Fin (k + 1) → ℕ}
    (hmem : ∀ n : ℕ, n ∈ S ↔ threshold p n ≤ n / (p.1 + 1)) (q r : ℕ) :
    (p.1 + 1) * q + r ∈ S ↔ threshold p r ≤ q + r / (p.1 + 1) := by
  rw [hmem, threshold_shift, Nat.mul_add_div (Nat.zero_lt_succ p.1)]

private lemma consecutive_mem {S : Set ℕ} {p : Σ k : ℕ, Fin (k + 1) → ℕ}
    (hmem : ∀ n : ℕ, n ∈ S ↔ threshold p n ≤ n / (p.1 + 1))
    (q : ℕ) {r : ℕ} (hr : r < p.1 + 1) :
    ((p.1 + 1) * q + r ∈ S ∧ (p.1 + 1) * q + r + 1 ∈ S) ↔
      max (threshold p r) (threshold p (r + 1) - (r + 1) / (p.1 + 1)) ≤ q := by
  rw [Nat.add_assoc, slice_mem hmem, slice_mem hmem, Nat.div_eq_of_lt hr,
    Nat.add_zero, max_le_iff, tsub_le_iff_right, Nat.add_comm q]

private lemma tail_mem_iff {S : Set ℕ} {p : Σ k : ℕ, Fin (k + 1) → ℕ}
    (hmem : ∀ n : ℕ, n ∈ S ↔ threshold p n ≤ n / (p.1 + 1)) (N : ℕ) :
    (∀ n : ℕ, N ≤ n → n ∈ S) ↔
      ∀ s : ℕ, s < p.1 + 1 → (p.1 + 1) * threshold p s + s + 1 ≤ p.1 + 1 + N := by
  let m := p.1 + 1
  constructor
  · intro ht s hs
    change m * threshold p s + s + 1 ≤ m + N
    cases hb : threshold p s with
    | zero => simp; omega
    | succ j =>
      have hbad : m * j + s ∉ S := by
        rw [slice_mem hmem, Nat.div_eq_of_lt hs, Nat.add_zero, hb]
        exact Nat.not_succ_le_self j
      have hlt : m * j + s < N := Nat.lt_of_not_ge fun h => hbad (ht _ h)
      rw [Nat.mul_succ]
      omega
  · intro ht n hn
    let s := n % m
    let q := n / m
    have hs : s < m := Nat.mod_lt _ (Nat.zero_lt_succ p.1)
    have hn' : m * q + s = n := by rw [Nat.add_comm]; exact Nat.mod_add_div n m
    rw [← hn', slice_mem hmem, Nat.div_eq_of_lt hs, Nat.add_zero]
    by_contra! hbad
    have hprod : m * (q + 1) ≤ m * threshold p s := Nat.mul_le_mul_left m (by omega)
    have hb := ht s hs
    change m * threshold p s + s + 1 ≤ m + N at hb
    rw [Nat.mul_succ] at hprod
    omega

private lemma avoid_tail {S : Set ℕ}
    (h : ∀ n : ℕ, n ∈ S → n + 1 ∈ S → n + 2 ∈ S) {n : ℕ}
    (hn : n ∈ S) (hn' : n + 1 ∈ S) : ∀ x : ℕ, n ≤ x → x ∈ S := by
  have hall (i : ℕ) : n + i ∈ S ∧ n + i + 1 ∈ S := by
    induction i with
    | zero => simpa using And.intro hn hn'
    | succ i ih => exact ⟨ih.2, h _ ih.1 ih.2⟩
  intro x hx
  simpa [Nat.add_sub_of_le hx] using (hall (x - n)).1

private lemma admissible_gives_numerical {S : Set ℕ} {p : Σ k : ℕ, Fin (k + 1) → ℕ}
    (h : admissible S p) : numerical S := by
  obtain ⟨hzero, _, hadd, htail, hmem⟩ := h
  let m := p.1 + 1
  refine ⟨(hmem 0).mpr (by simp [hzero]), ?_, ?_, ?_⟩
  · intro x y hx hy
    let r := x % m
    let s := y % m
    let u := x / m
    let v := y / m
    have hr : r < m := Nat.mod_lt _ (Nat.zero_lt_succ p.1)
    have hs : s < m := Nat.mod_lt _ (Nat.zero_lt_succ p.1)
    have hx' : x = m * u + r := by rw [Nat.add_comm]; exact (Nat.mod_add_div x m).symm
    have hy' : y = m * v + s := by rw [Nat.add_comm]; exact (Nat.mod_add_div y m).symm
    rw [hx', slice_mem hmem, Nat.div_eq_of_lt hr, Nat.add_zero] at hx
    rw [hy', slice_mem hmem, Nat.div_eq_of_lt hs, Nat.add_zero] at hy
    rw [hx', hy', show m * u + r + (m * v + s) = m * (u + v) + (r + s) by ring,
      slice_mem hmem]
    have hb := hadd r s hr hs
    omega
  · let N := m * max (threshold p 0) (threshold p 1 - 1 / m)
    refine ⟨N, (tail_mem_iff hmem N).mpr ?_⟩
    intro s hs
    simpa [N] using htail 0 s (Nat.zero_lt_succ p.1) hs
  · intro n hn hn'
    let r := n % m
    let q := n / m
    have hr : r < m := Nat.mod_lt _ (Nat.zero_lt_succ p.1)
    have hn'': m * q + r = n := by rw [Nat.add_comm]; exact Nat.mod_add_div n m
    rw [← hn''] at hn hn' ⊢
    have he := (consecutive_mem hmem q hr).mp ⟨hn, hn'⟩
    let N := m * max (threshold p r) (threshold p (r + 1) - (r + 1) / m) + r
    have hN : N ≤ m * q + r + 2 :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left m he) r).trans (by omega)
    exact (tail_mem_iff hmem N).mpr (fun s hs => htail r s hr hs) _ hN

private lemma admissible_first_positive {S : Set ℕ} {p : Σ k : ℕ, Fin (k + 1) → ℕ}
    (h : admissible S p) :
    (p.1 + 1 ∈ S) ∧ ∀ n : ℕ, 0 < n → n ∈ S → p.1 + 1 ≤ n := by
  obtain ⟨hz, hpositive, _, _, hmem⟩ := h
  constructor
  · have hh := (slice_mem hmem 1 0).mpr (by simp [hz])
    simpa using hh
  · intro n hn hs
    by_contra! hlt
    have hq := (hmem n).mp hs
    rw [Nat.div_eq_of_lt hlt] at hq
    exact (Nat.not_lt_of_ge hq) (hpositive n hn hlt)

private lemma admissible_unique {S : Set ℕ} {p q : Σ k : ℕ, Fin (k + 1) → ℕ}
    (hp : admissible S p) (hq : admissible S q) : p = q := by
  have hfirst := admissible_first_positive hp
  have hsecond := admissible_first_positive hq
  have hfirst_eq : p.1 = q.1 := by
    have h1 := hfirst.2 _ (Nat.zero_lt_succ _) hsecond.1
    have h2 := hsecond.2 _ (Nat.zero_lt_succ _) hfirst.1
    omega
  obtain ⟨k, f⟩ := p
  obtain ⟨l, g⟩ := q
  change k = l at hfirst_eq
  subst l
  congr 1
  funext i
  have hi := i.isLt
  obtain ⟨_, _, _, _, hpf⟩ := hp
  obtain ⟨_, _, _, _, hqg⟩ := hq
  have hf : (k + 1) * f i + i.val ∈ S :=
    (slice_mem hpf (f i) i.val).mpr (by simp [threshold, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi])
  have hg : (k + 1) * g i + i.val ∈ S :=
    (slice_mem hqg (g i) i.val).mpr (by simp [threshold, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi])
  have hfg := (slice_mem hqg (f i) i.val).mp hf
  have hgf := (slice_mem hpf (g i) i.val).mp hg
  simp [threshold, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi] at hfg hgf
  exact Nat.le_antisymm hgf hfg

private lemma numerical_has_admissible {S : Set ℕ} (h : numerical S) :
    ∃ p, admissible S p := by
  classical
  obtain ⟨hzero, hadd, ⟨c, hc⟩, hav⟩ := h
  have hex : ∃ k : ℕ, k + 1 ∈ S := ⟨c, hc _ (by omega)⟩
  let k := Nat.find hex
  let m := k + 1
  have hm : 0 < m := Nat.zero_lt_succ _
  have hmS : m ∈ S := Nat.find_spec hex
  have hmin {x : ℕ} (hx : 0 < x) (hxS : x ∈ S) : m ≤ x := by
    have hprev : (x - 1) + 1 ∈ S := by rwa [show (x - 1) + 1 = x by omega]
    have hb := Nat.find_min' hex hprev
    change k ≤ x - 1 at hb
    omega
  have hmul (q : ℕ) : m * q ∈ S := by
    induction q with
    | zero => simpa using hzero
    | succ q ih => rw [Nat.mul_succ]; exact hadd _ _ ih hmS
  have hslice (r : ℕ) : ∃ q : ℕ, m * q + r ∈ S := by
    refine ⟨c, hc _ ?_⟩
    exact (Nat.le_mul_of_pos_left c hm).trans (Nat.le_add_right _ _)
  let p : Σ j : ℕ, Fin (j + 1) → ℕ := ⟨k, fun i => Nat.find (hslice i)⟩
  have hp (n : ℕ) : threshold p n = Nat.find (hslice (n % m)) := rfl
  have hmem (n : ℕ) : n ∈ S ↔ threshold p n ≤ n / m := by
    rw [hp]
    constructor
    · intro hn
      apply Nat.find_min' (hslice (n % m))
      rwa [Nat.add_comm, Nat.mod_add_div]
    · intro hn
      let a := Nat.find (hslice (n % m))
      have ha : m * a + n % m ∈ S := Nat.find_spec (hslice (n % m))
      have hsum := hadd _ _ ha (hmul (n / m - a))
      have hh : a + (n / m - a) = n / m := by
        change a ≤ n / m at hn
        omega
      rwa [show m * a + n % m + m * (n / m - a) = n % m + m * (a + (n / m - a)) by ring,
        hh, Nat.mod_add_div] at hsum
  have hslice' (q r : ℕ) := slice_mem (p := p) hmem q r
  refine ⟨p, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, hmem⟩
  · have hz := (hmem 0).mp hzero
    simpa using hz
  · intro r hr hrm
    by_contra! hbad
    have hrs : r ∈ S := (hmem r).mpr (by
      have hzr : threshold p r = 0 := Nat.eq_zero_of_le_zero hbad
      rw [hzr]
      exact Nat.zero_le _)
    exact (Nat.not_le_of_gt hrm) (hmin hr hrs)
  · intro r s hr hs
    let a := threshold p r
    let b := threshold p s
    have har := (hslice' a r).mpr (Nat.le_add_right a _)
    have hbs := (hslice' b s).mpr (Nat.le_add_right b _)
    have hsum := hadd _ _ har hbs
    rw [show m * a + r + (m * b + s) = m * (a + b) + (r + s) by ring] at hsum
    exact (hslice' (a + b) (r + s)).mp hsum
  · intro r s hr hs
    let q := max (threshold p r) (threshold p (r + 1) - (r + 1) / m)
    let N := m * q + r
    have hpair := (consecutive_mem (p := p) hmem q hr).mpr le_rfl
    exact (tail_mem_iff (p := p) hmem N).mp (avoid_tail hav hpair.1 hpair.2) s hs

theorem wishpool_solution : wishpool_target_prop := by
  intro S
  change numerical S ↔ ∃! p, admissible S p
  constructor
  · intro h
    obtain ⟨p, hp⟩ := numerical_has_admissible h
    exact ⟨p, hp, fun q hq => admissible_unique hq hp⟩
  · rintro ⟨p, hp, _⟩
    exact admissible_gives_numerical hp
