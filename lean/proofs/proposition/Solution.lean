import Target

open Multiset

theorem RegImage.one (s : Multiset ℕ) : elementarySymmetricParts 1 s = s := by
  simp [elementarySymmetricParts, powersetCard_one, map_map]

theorem RegImage.pairs (a : ℕ) (s : Multiset ℕ) :
    elementarySymmetricParts 2 (a ::ₘ s) =
      elementarySymmetricParts 2 s + s.map (fun b => a * b) := by
  unfold elementarySymmetricParts
  rw [powersetCard_cons 1, map_add, powersetCard_one, map_map, map_map]
  simp [Function.comp_def]

def RegImage.moment (r : ℕ) (s : Multiset ℕ) := (s.map (fun a => a ^ r)).sum

theorem RegImage.square (r : ℕ) (s : Multiset ℕ) :
    RegImage.moment r s ^ 2 =
      RegImage.moment (r * 2) s + 2 * RegImage.moment r (elementarySymmetricParts 2 s) := by
  induction s using Multiset.induction_on with
  | empty =>
    have e : elementarySymmetricParts 2 0 = 0 := by
      unfold elementarySymmetricParts
      rw [powersetCard_zero_right 1, map_zero]
    simp [RegImage.moment, e]
  | cons a s ih =>
    have step : RegImage.moment r (s.map (fun b => a * b)) =
        a ^ r * RegImage.moment r s := by
      unfold RegImage.moment
      rw [map_map]
      simp only [Function.comp_apply, mul_pow]
      exact sum_map_mul_left
    have add (x y : Multiset ℕ) :
        RegImage.moment r (x + y) = RegImage.moment r x + RegImage.moment r y := by
      simp [RegImage.moment]
    have consMom (j : ℕ) : RegImage.moment j (a ::ₘ s) = a ^ j + RegImage.moment j s := by
      simp [RegImage.moment]
    rw [RegImage.pairs, add, step, consMom, consMom, pow_mul, add_sq, ih]
    ring

theorem RegImage.recover {s t : Multiset ℕ} (hs : s.sum = t.sum)
    (hp : elementarySymmetricParts 2 s = elementarySymmetricParts 2 t) (k : ℕ) :
    RegImage.moment (2 ^ k) s = RegImage.moment (2 ^ k) t := by
  induction k with
  | zero => simpa [RegImage.moment] using hs
  | succ k ih =>
    have h := RegImage.square (2 ^ k) s
    rw [ih, hp, RegImage.square (2 ^ k) t] at h
    rw [pow_succ]
    exact (Nat.add_right_cancel h).symm

-- One larger term eventually exceeds any fixed number of smaller terms.
theorem RegImage.growth {a b : ℕ} (h : b < a) (c : ℕ) :
    ∃ k : ℕ, c * b ^ (2 ^ k) < a ^ (2 ^ k) := by
  by_cases hb : b = 0
  · exact ⟨0, by simpa [hb] using (show 0 < a by omega)⟩
  have hb' : (0 : ℚ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  have hab : (1 : ℚ) < (a : ℚ) / b := (one_lt_div hb').2 (by exact_mod_cast h)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c : ℚ) hab
  have hl := hk.trans (pow_lt_pow_right₀ hab (Nat.lt_two_pow_self (n := k)))
  rw [div_pow] at hl
  have hm := (lt_div_iff₀ (pow_pos hb' _)).mp hl
  exact ⟨k, by exact_mod_cast hm⟩

theorem RegImage.dominated {s t : Multiset ℕ} {a : ℕ} (ha : a ∈ s) (ha' : 0 < a)
    (he : ∀ k : ℕ, RegImage.moment (2 ^ k) s = RegImage.moment (2 ^ k) t) :
    ∃ b ∈ t, a ≤ b := by
  by_contra! h
  obtain ⟨k, hk⟩ := RegImage.growth (show a - 1 < a by omega) t.card
  let r := 2 ^ k
  have lo : a ^ r ≤ RegImage.moment r s :=
    le_sum_of_mem (m := s.map (fun x => x ^ r)) (mem_map.mpr ⟨a, ha, rfl⟩)
  rw [show RegImage.moment r s = RegImage.moment r t from he k] at lo
  have hi : RegImage.moment r t ≤ t.card * (a - 1) ^ r := by
    have bound := sum_le_card_nsmul (t.map (fun x => x ^ r)) ((a - 1) ^ r) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      exact Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (h x hx)) r)
    simpa [RegImage.moment, smul_eq_mul] using bound
  exact (not_lt_of_ge (lo.trans hi)) hk

theorem RegImage.unique (s t : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a)
    (ht : ∀ a ∈ t, 0 < a)
    (he : ∀ k : ℕ, RegImage.moment (2 ^ k) s = RegImage.moment (2 ^ k) t) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases h : s = 0
    · subst s
      by_contra hn
      obtain ⟨a, ha, _⟩ := exists_max_image id (Ne.symm hn)
      obtain ⟨b, hb, _⟩ := RegImage.dominated ha (ht a ha) (fun k => (he k).symm)
      exact notMem_zero b hb
    obtain ⟨a, ha, hmax⟩ := exists_max_image id h
    obtain ⟨b, hb, hab⟩ := RegImage.dominated ha (hs a ha) he
    obtain ⟨c, hc, hbc⟩ := RegImage.dominated hb (ht b hb) (fun k => (he k).symm)
    have eq : b = a := le_antisymm (hbc.trans (hmax c hc)) hab
    subst b
    obtain ⟨u, rfl⟩ := exists_cons_of_mem ha
    obtain ⟨v, rfl⟩ := exists_cons_of_mem hb
    congr 1
    apply ih u (lt_cons_self u a) v
    · exact fun x hx => hs x (mem_cons_of_mem hx)
    · exact fun x hx => ht x (mem_cons_of_mem hx)
    · intro k
      simpa [RegImage.moment] using he k

theorem RegImage.regular {p : ℕ} (hp : Nat.Prime p) (s : Multiset ℕ) (hc : 2 ≤ s.card) :
    (∀ a ∈ elementarySymmetricParts 2 s, ¬ p ∣ a) ↔ (∀ a ∈ s, ¬ p ∣ a) := by
  constructor
  · intro h a ha hd
    obtain ⟨t, rfl⟩ := exists_cons_of_mem ha
    rw [card_cons] at hc
    obtain ⟨b, hb⟩ := card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
    rw [RegImage.pairs] at h
    exact h (a * b) (mem_add.mpr (Or.inr (mem_map.mpr ⟨b, hb, rfl⟩))) (dvd_mul_of_dvd_left hd b)
  · intro h y hy hd
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
    have hsub := (mem_powersetCard.mp hu).1
    have aux (v : Multiset ℕ) (hv : ∀ a ∈ v, ¬ p ∣ a) : ¬ p ∣ v.prod := by
      induction v using Multiset.induction_on with
      | empty => simpa using hp.not_dvd_one
      | cons a v ih =>
        rw [prod_cons, hp.dvd_mul]
        exact not_or.mpr ⟨hv a (mem_cons_self _ _), ih (fun b hb => hv b (mem_cons_of_mem hb))⟩
    exact aux u (fun a ha => h a (mem_of_le hsub ha)) hd

def RegImage.domain (p n : ℕ) : Set (Multiset ℕ) :=
  {s | (∀ a ∈ s, ¬ p ∣ a) ∧ (∀ a ∈ s, 0 < a) ∧ s.sum = n ∧ 2 ≤ s.card}

theorem RegImage.finite (p n : ℕ) : (RegImage.domain p n).Finite := by
  apply (Set.finite_range (Nat.Partition.parts (n := n))).subset
  intro s hs
  exact ⟨⟨s, fun {a} ha => hs.2.1 a ha, hs.2.2.1⟩, rfl⟩

theorem RegImage.second {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    (regularSymmetricImages p 2 n).ncard = (RegImage.domain p n).ncard := by
  have eq : regularSymmetricImages p 2 n = elementarySymmetricParts 2 '' RegImage.domain p n := by
    ext y
    constructor
    · rintro ⟨h, s, hs, he, hc, rfl⟩
      exact ⟨s, ⟨(RegImage.regular hp s hc).mp h, hs, he, hc⟩, rfl⟩
    · rintro ⟨s, ⟨h, hs, he, hc⟩, rfl⟩
      exact ⟨(RegImage.regular hp s hc).mpr h, s, hs, he, hc, rfl⟩
  rw [eq]
  apply Set.InjOn.ncard_image
  intro s hs t ht h
  exact RegImage.unique s t hs.2.1 ht.2.1
    (RegImage.recover (hs.2.2.1.trans ht.2.2.1.symm) h)

theorem RegImage.first (p n : ℕ) (s : Multiset ℕ) :
    s ∈ regularSymmetricImages p 1 n ↔ s ∈ RegImage.domain p n ∨ (s = {n} ∧ ¬ p ∣ n) := by
  constructor
  · rintro ⟨h, t, ht, he, hc, eq⟩
    rw [RegImage.one] at eq
    subst s
    by_cases h2 : 2 ≤ t.card
    · exact Or.inl ⟨h, ht, he, h2⟩
    obtain ⟨a, rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
    rw [sum_singleton] at he
    subst a
    exact Or.inr ⟨rfl, h n (by simp)⟩
  · rintro (⟨h, hs, he, hc⟩ | ⟨rfl, hd⟩)
    · exact ⟨h, s, hs, he, by omega, RegImage.one s⟩
    · have hn : 0 < n := Nat.pos_of_ne_zero (fun e => hd (e.symm ▸ dvd_zero p))
      exact ⟨by simpa using hd, {n}, by simpa using hn, by simp, by simp, RegImage.one _⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro p n hp
  rw [RegImage.second hp]
  split_ifs with hd
  · have eq : regularSymmetricImages p 1 n = RegImage.domain p n := by
      ext s
      simp [RegImage.first, hd]
    rw [eq, sub_self]
  · have eq : regularSymmetricImages p 1 n = insert {n} (RegImage.domain p n) := by
      ext s
      simp [RegImage.first, hd, or_comm]
    have hn : ({n} : Multiset ℕ) ∉ RegImage.domain p n := by
      intro h
      simpa using h.2.2.2
    rw [eq, Set.ncard_insert_of_notMem hn (RegImage.finite p n)]
    omega
