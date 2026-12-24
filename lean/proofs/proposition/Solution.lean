import Target

private def isSeparated (n lowerParity : ℕ) (q : Nat.Partition n) : Prop :=
  ∀ a ∈ q.parts, ∀ b ∈ q.parts,
    a % 2 = lowerParity → b % 2 = 1 - lowerParity → a < b

private def distinctEvens {n : ℕ} (q : Nat.Partition n) : Prop :=
  (q.parts.filter (fun part => part % 2 = 0)).Nodup

private abbrev ParSet (n lowerParity : ℕ) : Type :=
  {q : Nat.Partition n // isSeparated n lowerParity q ∧ distinctEvens q}

private noncomputable def countPar (n lowerParity : ℕ) : ℕ :=
  Nat.card (ParSet n lowerParity)

private abbrev OddRC (r c n : ℕ) : Type :=
  {p : Nat.Partition n // (∀ a ∈ p.parts, a % 2 = 1 ∧ r ≤ a) ∧ c ≤ p.parts.card}

private noncomputable def oddRC (r c n : ℕ) : ℕ :=
  Nat.card (OddRC r c n)

private noncomputable def oddR (r n : ℕ) : ℕ :=
  oddRC r 0 n

private noncomputable def oddCount (n : ℕ) : ℕ :=
  oddR 1 n

private lemma oddRC_zero (r c : ℕ) : oddRC r c 0 = if c = 0 then 1 else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp only [oddRC, ↓reduceIte]
    have huniq : Unique (OddRC r 0 0) :=
      { default := ⟨⟨0, by simp, by simp⟩, by simp, by simp⟩
        uniq := fun p => by
          apply Subtype.ext
          apply Nat.Partition.ext
          have hs := p.1.parts_sum
          by_contra hne
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
          have hpos : 0 < a := p.1.parts_pos ha
          have hle : a ≤ p.1.parts.sum := Multiset.le_sum_of_mem ha
          omega }
    exact Nat.card_unique
  · simp only [oddRC, hc, ↓reduceIte]
    have hempty : IsEmpty (OddRC r c 0) := ⟨fun p => by
      have hcard : p.1.parts.card = 0 := by
        by_contra hne
        have hne0 : p.1.parts ≠ 0 := by
          intro h0; rw [h0] at hne; simp at hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne0
        have hpos : 0 < a := p.1.parts_pos ha
        have hle : a ≤ p.1.parts.sum := Multiset.le_sum_of_mem ha
        have hs := p.1.parts_sum
        omega
      have := p.2.2
      omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma oddRC_lt {r c n : ℕ} (hn : 0 < n) (hlt : n < r) : oddRC r c n = 0 := by
  have hempty : IsEmpty (OddRC r c n) := ⟨fun p => by
    have hne : p.1.parts ≠ 0 := by
      intro h0
      have hs := p.1.parts_sum
      rw [h0] at hs
      simp at hs
      omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hle : a ≤ p.1.parts.sum := Multiset.le_sum_of_mem ha
    have hra : r ≤ a := (p.2.1 a ha).2
    have hs := p.1.parts_sum
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma oddRC_step {r c n : ℕ} (hr : r % 2 = 1) (hrn : r ≤ n) :
    oddRC r c n = oddRC r (c - 1) (n - r) + oddRC (r + 2) c n := by
  classical
  have hrpos : 0 < r := by omega
  let e : OddRC r c n ≃ OddRC r (c - 1) (n - r) ⊕ OddRC (r + 2) c n :=
    { toFun := fun p =>
        if hmem : r ∈ p.1.parts then
          Sum.inl ⟨⟨p.1.parts.erase r,
            fun ha => p.1.parts_pos (Multiset.mem_of_mem_erase ha),
            by
              have hs := p.1.parts_sum
              have hcons := Multiset.cons_erase hmem
              have hsum : (r ::ₘ p.1.parts.erase r).sum = n := by rw [hcons]; exact hs
              rw [Multiset.sum_cons] at hsum
              omega⟩,
            fun a ha => p.2.1 a (Multiset.mem_of_mem_erase ha),
            by
              dsimp
              have hc := p.2.2
              have hcard := Multiset.card_erase_of_mem hmem
              rw [hcard, Nat.pred_eq_sub_one]
              omega⟩
        else
          Sum.inr ⟨p.1, fun a ha => by
            have ⟨hodd, hle⟩ := p.2.1 a ha
            refine ⟨hodd, ?_⟩
            have hne : a ≠ r := fun heq => hmem (heq ▸ ha)
            omega,
            p.2.2⟩
      invFun := fun s =>
        match s with
        | Sum.inl p =>
          ⟨⟨r ::ₘ p.1.parts,
            fun ha => by
              rcases Multiset.mem_cons.mp ha with rfl | ha'
              · exact hrpos
              · exact p.1.parts_pos ha',
            by rw [Multiset.sum_cons, p.1.parts_sum]; omega⟩,
            fun a ha => by
              rcases Multiset.mem_cons.mp ha with rfl | ha'
              · exact ⟨hr, le_rfl⟩
              · exact p.2.1 a ha',
            by dsimp; rw [Multiset.card_cons]; have := p.2.2; omega⟩
        | Sum.inr p =>
          ⟨p.1, fun a ha => by
            have ⟨hodd, hle⟩ := p.2.1 a ha
            exact ⟨hodd, by omega⟩,
            p.2.2⟩
      left_inv := fun p => by
        by_cases hmem : r ∈ p.1.parts
        · simp only [dite_eq_left, hmem]
          apply Subtype.ext; apply Nat.Partition.ext
          exact Multiset.cons_erase hmem
        · simp only [hmem, ↓reduceDIte]
      right_inv := fun s => by
        cases s with
        | inl p =>
          have hmem : r ∈ r ::ₘ p.1.parts := Multiset.mem_cons_self r _
          simp only [dite_eq_left, hmem]
          apply congrArg Sum.inl
          apply Subtype.ext; apply Nat.Partition.ext
          exact Multiset.erase_cons_head r p.1.parts
        | inr p =>
          have hmem : r ∉ p.1.parts := fun hm => by
            have := (p.2.1 r hm).2; omega
          simp only [hmem, ↓reduceDIte] }
  rw [oddRC, oddRC, oddRC, Nat.card_congr e, Nat.card_sum]

private lemma oddR_step_ge {r n : ℕ} (hr : r % 2 = 1) (hrn : r ≤ n) :
    oddR r n = oddR r (n - r) + oddR (r + 2) n := by
  simpa [oddR] using oddRC_step (c := 0) hr hrn

private lemma oddR_step_lt {r n : ℕ} (hr : r % 2 = 1) (hlt : n < r) :
    oddR r n = oddR (r + 2) n := by
  by_cases hn : n = 0
  · subst hn; simp [oddR, oddRC_zero]
  · have h1 := oddRC_lt (r := r) (c := 0) (n := n) (by omega) hlt
    have h2 := oddRC_lt (r := r + 2) (c := 0) (n := n) (by omega) (by omega)
    simp [oddR, h1, h2]

private lemma oddR_shift2 {r n : ℕ} (hr : r % 2 = 1) (hrn : r ≤ n) :
    oddR (r + 2) n ≤ oddR r (n - 2) := by
  classical
  have hrpos : 0 < r := by omega
  let f : OddRC (r + 2) 0 n → OddRC r 0 (n - 2) := fun p =>
    match hL : p.1.parts.sort (· ≤ ·) with
    | [] =>
      False.elim (by
        have h0 : p.1.parts = 0 := by
          rw [← p.1.parts.sort_eq (· ≤ ·), hL]; rfl
        have hs := p.1.parts_sum
        rw [h0] at hs; simp at hs; omega)
    | s :: rest =>
      have hs_mem : s ∈ p.1.parts := by
        rw [← p.1.parts.sort_eq (· ≤ ·), hL]; simp
      have hs_prop := p.2.1 s hs_mem
      ⟨⟨((s - 2) :: rest : List ℕ),
        fun {a} ha => by
          rw [Multiset.mem_coe, List.mem_cons] at ha
          rcases ha with rfl | ha'
          · omega
          · apply p.1.parts_pos
            rw [← p.1.parts.sort_eq (· ≤ ·), hL]
            exact Multiset.mem_coe.mpr (List.mem_cons_of_mem s ha'),
        by
          have hsum : (s :: rest).sum = n := by
            have := p.1.parts_sum
            rw [← p.1.parts.sort_eq (· ≤ ·), hL, Multiset.sum_coe] at this
            exact this
          rw [Multiset.sum_coe, List.sum_cons]
          rw [List.sum_cons] at hsum
          omega⟩,
        fun a ha => by
          rw [Multiset.mem_coe, List.mem_cons] at ha
          rcases ha with rfl | ha'
          · omega
          · have hm : a ∈ p.1.parts := by
              rw [← p.1.parts.sort_eq (· ≤ ·), hL]
              exact Multiset.mem_coe.mpr (List.mem_cons_of_mem s ha')
            have ⟨ho, hle⟩ := p.2.1 a hm
            exact ⟨ho, by omega⟩,
        Nat.zero_le _⟩
  have hfinj : Function.Injective f := by
    intro p1 p2 heq
    have hparts : (f p1).1.parts = (f p2).1.parts := congrArg (fun x => x.1.parts) heq
    have hne1 : p1.1.parts.sort (· ≤ ·) ≠ [] := by
      intro hnil
      have h0 : p1.1.parts = 0 := by rw [← p1.1.parts.sort_eq (· ≤ ·), hnil]; rfl
      have hs := p1.1.parts_sum; rw [h0] at hs; simp at hs; omega
    have hne2 : p2.1.parts.sort (· ≤ ·) ≠ [] := by
      intro hnil
      have h0 : p2.1.parts = 0 := by rw [← p2.1.parts.sort_eq (· ≤ ·), hnil]; rfl
      have hs := p2.1.parts_sum; rw [h0] at hs; simp at hs; omega
    obtain ⟨s1, rest1, hL1⟩ := List.exists_cons_of_ne_nil hne1
    obtain ⟨s2, rest2, hL2⟩ := List.exists_cons_of_ne_nil hne2
    have hpw1 : ((s1 - 2) :: rest1).Pairwise (· ≤ ·) := by
      have hpw := p1.1.parts.pairwise_sort (· ≤ ·)
      rw [hL1, List.pairwise_cons] at hpw
      rw [List.pairwise_cons]
      exact ⟨fun a ha => by have := hpw.1 a ha; omega, hpw.2⟩
    have hpw2 : ((s2 - 2) :: rest2).Pairwise (· ≤ ·) := by
      have hpw := p2.1.parts.pairwise_sort (· ≤ ·)
      rw [hL2, List.pairwise_cons] at hpw
      rw [List.pairwise_cons]
      exact ⟨fun a ha => by have := hpw.1 a ha; omega, hpw.2⟩
    have hp1 : (f p1).1.parts = ↑((s1 - 2) :: rest1) := by dsimp only [f]; split <;> simp_all
    have hp2 : (f p2).1.parts = ↑((s2 - 2) :: rest2) := by dsimp only [f]; split <;> simp_all
    have hperm : ((s1 - 2) :: rest1).Perm ((s2 - 2) :: rest2) := by
      rw [← Multiset.coe_eq_coe, ← hp1, ← hp2]
      exact hparts
    have hlist_eq : (s1 - 2) :: rest1 = (s2 - 2) :: rest2 :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2 hperm
    have hs1_ge : r + 2 ≤ s1 :=
      (p1.2.1 s1 (by rw [← p1.1.parts.sort_eq (· ≤ ·), hL1]; simp)).2
    have hs2_ge : r + 2 ≤ s2 :=
      (p2.2.1 s2 (by rw [← p2.1.parts.sort_eq (· ≤ ·), hL2]; simp)).2
    injection hlist_eq with hs_eq hrest_eq
    have hs12 : s1 = s2 := by omega
    apply Subtype.ext; apply Nat.Partition.ext
    rw [← p1.1.parts.sort_eq (· ≤ ·), ← p2.1.parts.sort_eq (· ≤ ·), hL1, hL2, hs12, hrest_eq]
  exact Nat.card_le_card_of_injective f hfinj

private lemma oddR_le_shift2 {r n : ℕ} (hr : r % 2 = 1) (hrn : r ≤ n) :
    oddR r n ≤ oddR r (n - 2) + oddR r (n - r) := by
  rw [oddR_step_ge hr hrn, add_comm]
  exact Nat.add_le_add_right (oddR_shift2 hr hrn) _

-- Part 2a: Partition decomposition by number of even parts

private def evenParts {n : ℕ} (q : Nat.Partition n) : Multiset ℕ :=
  q.parts.filter (fun a => a % 2 = 0)

private def oddParts {n : ℕ} (q : Nat.Partition n) : Multiset ℕ :=
  q.parts.filter (fun a => a % 2 ≠ 0)

private lemma even_add_odd {n : ℕ} (q : Nat.Partition n) :
    evenParts q + oddParts q = q.parts :=
  Multiset.filter_add_not (fun a => a % 2 = 0) q.parts

private abbrev ParK (n lp k : ℕ) : Type :=
  {q : ParSet n lp // (evenParts q.1).card = k}

private noncomputable def cardA (n k : ℕ) : ℕ := Nat.card (ParK n 0 k)
private noncomputable def cardB (n k : ℕ) : ℕ := Nat.card (ParK n 1 k)

private lemma cardA_zero (n : ℕ) : cardA n 0 = oddCount n := by
  let e : ParK n 0 0 ≃ OddRC 1 0 n :=
    { toFun := fun q => ⟨q.1.1, fun a ha => by
        have hne : a % 2 ≠ 0 := by
          intro hev
          have hmem : a ∈ evenParts q.1.1 := Multiset.mem_filter.mpr ⟨ha, hev⟩
          have hcard0 : (evenParts q.1.1).card = 0 := q.2
          rw [Multiset.card_eq_zero] at hcard0
          rw [hcard0] at hmem
          exact Multiset.notMem_zero a hmem
        have hpos := q.1.1.parts_pos ha
        omega, Nat.zero_le _⟩
      invFun := fun p => ⟨⟨p.1, fun a ha b hb ha0 hb1 => by
        have := (p.2.1 a ha).1; omega,
        by
          have h0 : p.1.parts.filter (fun part => part % 2 = 0) = 0 := by
            rw [Multiset.filter_eq_nil]
            intro a ha; have := (p.2.1 a ha).1; omega
          rw [distinctEvens, h0]; exact Multiset.nodup_zero⟩,
        by
          have h0 : evenParts p.1 = 0 := by
            rw [evenParts, Multiset.filter_eq_nil]
            intro a ha; have := (p.2.1 a ha).1; omega
          rw [h0]; rfl⟩
      left_inv := fun q => Subtype.ext (Subtype.ext rfl)
      right_inv := fun p => Subtype.ext rfl }
  exact Nat.card_congr e

private lemma cardB_zero (n : ℕ) : cardB n 0 = oddCount n := by
  let e : ParK n 1 0 ≃ OddRC 1 0 n :=
    { toFun := fun q => ⟨q.1.1, fun a ha => by
        have hne : a % 2 ≠ 0 := by
          intro hev
          have hmem : a ∈ evenParts q.1.1 := Multiset.mem_filter.mpr ⟨ha, hev⟩
          have hcard0 : (evenParts q.1.1).card = 0 := q.2
          rw [Multiset.card_eq_zero] at hcard0
          rw [hcard0] at hmem
          exact Multiset.notMem_zero a hmem
        have hpos := q.1.1.parts_pos ha
        omega, Nat.zero_le _⟩
      invFun := fun p => ⟨⟨p.1, fun a ha b hb ha1 hb0 => by
        have := (p.2.1 b hb).1; omega,
        by
          have h0 : p.1.parts.filter (fun part => part % 2 = 0) = 0 := by
            rw [Multiset.filter_eq_nil]
            intro a ha; have := (p.2.1 a ha).1; omega
          rw [distinctEvens, h0]; exact Multiset.nodup_zero⟩,
        by
          have h0 : evenParts p.1 = 0 := by
            rw [evenParts, Multiset.filter_eq_nil]
            intro a ha; have := (p.2.1 a ha).1; omega
          rw [h0]; rfl⟩
      left_inv := fun q => Subtype.ext (Subtype.ext rfl)
      right_inv := fun p => Subtype.ext rfl }
  exact Nat.card_congr e

private lemma multiset_card_le_sum (s : Multiset ℕ) (hpos : ∀ a ∈ s, 1 ≤ a) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons, Multiset.sum_cons]
    have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a t)
    have ht : t.card ≤ t.sum := ih (fun b hb => hpos b (Multiset.mem_cons_of_mem hb))
    omega

private lemma evenParts_card_le {n : ℕ} (q : Nat.Partition n) : (evenParts q).card ≤ n := by
  have h1 : (evenParts q).card ≤ q.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have h2 : q.parts.card ≤ q.parts.sum := multiset_card_le_sum q.parts (fun a ha => q.parts_pos ha)
  have h3 := q.parts_sum
  omega

private lemma countPar_decomp (n lp : ℕ) :
    countPar n lp = ∑ k ∈ Finset.range (n + 1), Nat.card (ParK n lp k) := by
  classical
  let e : ParSet n lp ≃ Σ k : Fin (n + 1), ParK n lp k.1 :=
    { toFun := fun q => ⟨⟨(evenParts q.1).card, Nat.lt_succ_of_le (evenParts_card_le q.1)⟩, ⟨q, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun q => rfl
      right_inv := fun x => by
        rcases x with ⟨k, ⟨q, hq⟩⟩
        have hk : (⟨(evenParts q.1).card, Nat.lt_succ_of_le (evenParts_card_le q.1)⟩ : Fin (n + 1)) = k :=
          Fin.ext hq
        cases hk
        rfl }
  rw [countPar, Nat.card_congr e, Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun k => Nat.card (ParK n lp k)) (n + 1)

private lemma countPar_zero_eq (n : ℕ) :
    countPar n 0 = oddCount n + ∑ k ∈ Finset.Icc 1 n, cardA n k := by
  rw [countPar_decomp, Finset.sum_range_succ']
  have h0 : Nat.card (ParK n 0 0) = oddCount n := cardA_zero n
  rw [h0, add_comm]
  congr 1
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi; simp at hi ⊢; omega
  · intro i1 _ i2 _ h; omega
  · intro k hk; simp at hk; exact ⟨k - 1, by simp; omega, by omega⟩
  · intro i _; rfl

private lemma countPar_one_eq (n : ℕ) :
    countPar n 1 = oddCount n + ∑ k ∈ Finset.Icc 1 n, cardB n k := by
  rw [countPar_decomp, Finset.sum_range_succ']
  have h0 : Nat.card (ParK n 1 0) = oddCount n := cardB_zero n
  rw [h0, add_comm]
  congr 1
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi; simp at hi ⊢; omega
  · intro i1 _ i2 _ h; omega
  · intro k hk; simp at hk; exact ⟨k - 1, by simp; omega, by omega⟩
  · intro i _; rfl

-- Part 2b: Sorted list shift helpers for B_k and A_k bijections

private def subOddAux (off : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - off) :: subOddAux (off + 2) xs

private def addOddAux (off : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x + off) :: addOddAux (off + 2) xs

private lemma subOddAux_len (off : ℕ) (L : List ℕ) : (subOddAux off L).length = L.length := by
  induction L generalizing off with
  | nil => rfl
  | cons x xs ih => simp [subOddAux, ih]

private lemma addOddAux_len (off : ℕ) (L : List ℕ) : (addOddAux off L).length = L.length := by
  induction L generalizing off with
  | nil => rfl
  | cons x xs ih => simp [addOddAux, ih]

private lemma addOddAux_sum (off : ℕ) (L : List ℕ) :
    (addOddAux off L).sum = L.sum + L.length * off + L.length * (L.length - 1) := by
  induction L generalizing off with
  | nil => simp [addOddAux]
  | cons x xs ih =>
    simp only [addOddAux, List.sum_cons, List.length_cons, ih]
    cases h : xs.length with
    | zero => simp; ring
    | succ m =>
      have : m + 1 - 1 = m := by omega
      have : m + 1 + 1 - 1 = m + 1 := by omega
      nlinarith

private lemma addOddAux_sum_one (L : List ℕ) :
    (addOddAux 1 L).sum = L.sum + L.length * L.length := by
  have h := addOddAux_sum 1 L
  cases hl : L.length with
  | zero => simp [hl] at h ⊢; exact h
  | succ m =>
    rw [hl] at h
    have : m + 1 - 1 = m := by omega
    nlinarith

private lemma subOddAux_addOddAux (off : ℕ) (L : List ℕ) :
    subOddAux off (addOddAux off L) = L := by
  induction L generalizing off with
  | nil => rfl
  | cons x xs ih => simp [addOddAux, subOddAux, ih]

private lemma addOddAux_subOddAux (off : ℕ) (L : List ℕ)
    (hge : ∀ i (hi : i < L.length), off + 2 * i ≤ L[i]) :
    addOddAux off (subOddAux off L) = L := by
  induction L generalizing off with
  | nil => rfl
  | cons x xs ih =>
    simp only [subOddAux, addOddAux]
    have hx : off ≤ x := by have h := hge 0 (by simp); simpa using h
    have hxs : ∀ i (hi : i < xs.length), (off + 2) + 2 * i ≤ xs[i] := by
      intro i hi
      have h := hge (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      omega
    rw [Nat.sub_add_cancel hx, ih (off + 2) hxs]

private lemma subOddAux_sum_one (L : List ℕ)
    (hge : ∀ i (hi : i < L.length), 1 + 2 * i ≤ L[i]) :
    (subOddAux 1 L).sum + L.length * L.length = L.sum := by
  have h := addOddAux_sum_one (subOddAux 1 L)
  rw [addOddAux_subOddAux 1 L hge, subOddAux_len] at h
  omega

private lemma pairwise_strict_even_bound (off : ℕ) (L : List ℕ)
    (hpw : L.Pairwise (· < ·)) (hev : ∀ x ∈ L, x % 2 = 0)
    (hhead : ∀ x ∈ L, off + 1 ≤ x) :
    ∀ i (hi : i < L.length), off + 1 + 2 * i ≤ L[i] := by
  induction L generalizing off with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      have h := hhead x (by simp); simpa using h
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [List.pairwise_cons] at hpw
      have hx_ev : x % 2 = 0 := hev x (by simp)
      have hx_ge : off + 1 ≤ x := hhead x (by simp)
      have hxs_head : ∀ y ∈ xs, (off + 2) + 1 ≤ y := by
        intro y hy
        have hlt : x < y := hpw.1 y hy
        have hy_ev : y % 2 = 0 := hev y (by simp [hy])
        omega
      have hrec := ih (off + 2) hpw.2 (fun y hy => hev y (by simp [hy])) hxs_head j (by simp at hi; omega)
      omega

private lemma subOddAux_pairwise_le (off : ℕ) (L : List ℕ)
    (hpw : L.Pairwise (· < ·)) (hev : ∀ x ∈ L, x % 2 = 0)
    (hhead : ∀ x ∈ L, off + 1 ≤ x) :
    (subOddAux off L).Pairwise (· ≤ ·) := by
  induction L generalizing off with
  | nil => simp [subOddAux]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    simp only [subOddAux, List.pairwise_cons]
    have hx_ev : x % 2 = 0 := hev x (by simp)
    have hx_ge : off + 1 ≤ x := hhead x (by simp)
    have hxs_head : ∀ y ∈ xs, (off + 2) + 1 ≤ y := by
      intro y hy
      have hlt : x < y := hpw.1 y hy
      have hy_ev : y % 2 = 0 := hev y (by simp [hy])
      omega
    have hxs_pw := ih (off + 2) hpw.2 (fun y hy => hev y (by simp [hy])) hxs_head
    refine ⟨?_, hxs_pw⟩
    cases xs with
    | nil => simp [subOddAux]
    | cons y ys =>
      intro z hz
      have hzy : y - (off + 2) ≤ z := by
        simp only [subOddAux, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_rfl
        · rw [subOddAux, List.pairwise_cons] at hxs_pw
          exact hxs_pw.1 z hz'
      have hlt : x < y := hpw.1 y (by simp)
      have hy_ev : y % 2 = 0 := hev y (by simp)
      omega

private lemma subOddAux_mem_props (off : ℕ) (L : List ℕ)
    (hoff : off % 2 = 1) (hpw : L.Pairwise (· < ·)) (hev : ∀ x ∈ L, x % 2 = 0)
    (hhead : ∀ x ∈ L, off + 1 ≤ x) :
    ∀ z ∈ subOddAux off L, z % 2 = 1 ∧ 1 ≤ z := by
  induction L generalizing off with
  | nil => simp [subOddAux]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    simp only [subOddAux, List.mem_cons]
    rintro z (rfl | hz)
    · have hx_ev := hev x (by simp)
      have hx_ge := hhead x (by simp)
      omega
    · have hxs_head : ∀ y ∈ xs, (off + 2) + 1 ≤ y := by
        intro y hy
        have hlt := hpw.1 y hy
        have hy_ev := hev y (by simp [hy])
        have hx_ev := hev x (by simp)
        have hx_ge := hhead x (by simp)
        omega
      exact ih (off + 2) (by omega) hpw.2 (fun y hy => hev y (by simp [hy])) hxs_head z hz

private lemma subOddAux_ge_of_gt (off a : ℕ) (L : List ℕ)
    (hpw : L.Pairwise (· < ·)) (hev : ∀ y ∈ L, y % 2 = 0)
    (hhead : ∀ y ∈ L, off + 1 ≤ y) (hgt : ∀ y ∈ L, a < y) :
    ∀ z ∈ subOddAux off L, a - (off - 1) ≤ z := by
  cases L with
  | nil => simp [subOddAux]
  | cons x xs =>
    have hpw' := subOddAux_pairwise_le off (x :: xs) hpw hev hhead
    simp only [subOddAux, List.pairwise_cons] at hpw'
    intro z hz
    have hxz : x - off ≤ z := by
      simp only [subOddAux, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact le_rfl
      · exact hpw'.1 z hz'
    have hax : a < x := hgt x (by simp)
    omega

private lemma addOddAux_pairwise_lt (off : ℕ) (L : List ℕ) (hpw : L.Pairwise (· ≤ ·)) :
    (addOddAux off L).Pairwise (· < ·) := by
  induction L generalizing off with
  | nil => simp [addOddAux]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    simp only [addOddAux, List.pairwise_cons]
    have hxs_pw := ih (off + 2) hpw.2
    refine ⟨?_, hxs_pw⟩
    cases xs with
    | nil => simp [addOddAux]
    | cons y ys =>
      intro z hz
      have hzy : y + (off + 2) ≤ z := by
        simp only [addOddAux, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_rfl
        · rw [addOddAux, List.pairwise_cons] at hxs_pw
          exact le_of_lt (hxs_pw.1 z hz')
      have hxy : x ≤ y := hpw.1 y (by simp)
      omega

private lemma addOddAux_mem_props (off : ℕ) (L : List ℕ)
    (hoff : off % 2 = 1) (hodd : ∀ x ∈ L, x % 2 = 1) :
    ∀ z ∈ addOddAux off L, z % 2 = 0 ∧ off + 1 ≤ z := by
  induction L generalizing off with
  | nil => simp [addOddAux]
  | cons x xs ih =>
    simp only [addOddAux, List.mem_cons]
    rintro z (rfl | hz)
    · have hx := hodd x (by simp); omega
    · have ⟨h1, h2⟩ := ih (off + 2) (by omega) (fun y hy => hodd y (by simp [hy])) z hz
      exact ⟨h1, by omega⟩

private lemma addOddAux_gt_of_le (off b : ℕ) (L : List ℕ) (hge : ∀ x ∈ L, b ≤ x) (hoff : 1 ≤ off) :
    ∀ z ∈ addOddAux off L, b < z := by
  induction L generalizing off with
  | nil => simp [addOddAux]
  | cons x xs ih =>
    simp only [addOddAux, List.mem_cons]
    rintro z (rfl | hz)
    · have := hge x (by simp); omega
    · exact ih (off + 2) (fun y hy => hge y (by simp [hy])) (by omega) z hz

-- Descending versions for A_k (applying addOddAux 1 to descending evens, subOddAux 1 to descending odds)

private lemma addOddAux_desc_pairwise_ge (off : ℕ) (L : List ℕ)
    (hpw : L.Pairwise (· > ·)) (hev : ∀ x ∈ L, x % 2 = 0) :
    (addOddAux off L).Pairwise (· ≥ ·) := by
  induction L generalizing off with
  | nil => simp [addOddAux]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    simp only [addOddAux, List.pairwise_cons]
    have hxs_pw := ih (off + 2) hpw.2 (fun y hy => hev y (by simp [hy]))
    refine ⟨?_, hxs_pw⟩
    cases xs with
    | nil => simp [addOddAux]
    | cons y ys =>
      intro z hz
      have hzy : y + (off + 2) ≥ z := by
        simp only [addOddAux, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_rfl
        · rw [addOddAux, List.pairwise_cons] at hxs_pw
          exact hxs_pw.1 z hz'
      have hgt : x > y := hpw.1 y (by simp)
      have hx_ev := hev x (by simp)
      have hy_ev := hev y (by simp)
      omega

private lemma addOddAux_desc_mem_ge (off : ℕ) (L : List ℕ)
    (hoff : off % 2 = 1) (hpw : L.Pairwise (· > ·)) (hev : ∀ x ∈ L, x % 2 = 0)
    (hpos : ∀ x ∈ L, 2 ≤ x) :
    ∀ z ∈ addOddAux off L, z % 2 = 1 ∧ off + 2 * L.length ≤ z := by
  induction L generalizing off with
  | nil => simp [addOddAux]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    simp only [addOddAux, List.mem_cons, List.length_cons]
    have hxs_rec := ih (off + 2) (by omega) hpw.2 (fun y hy => hev y (by simp [hy]))
      (fun y hy => hpos y (by simp [hy]))
    rintro z (rfl | hz)
    · have hx_ev := hev x (by simp)
      have hx_pos := hpos x (by simp)
      cases xs with
      | nil => simp only [List.length_nil]; omega
      | cons y ys =>
        have hy_prop := hxs_rec (y + (off + 2)) (by simp [addOddAux])
        have hgt : x > y := hpw.1 y (by simp)
        have hy_ev := hev y (by simp)
        simp only [List.length_cons] at hy_prop ⊢
        omega
    · have ⟨h1, h2⟩ := hxs_rec z hz
      exact ⟨h1, by omega⟩

private lemma addOddAux_desc_le_of_lt (off b : ℕ) (L : List ℕ)
    (hpw : L.Pairwise (· > ·)) (hev : ∀ x ∈ L, x % 2 = 0)
    (hlt : ∀ x ∈ L, x < b) (hoff : off = 1) :
    ∀ z ∈ addOddAux off L, z ≤ b := by
  cases L with
  | nil => simp [addOddAux]
  | cons x xs =>
    have hpw' := addOddAux_desc_pairwise_ge off (x :: xs) hpw hev
    simp only [addOddAux, List.pairwise_cons] at hpw'
    intro z hz
    have hzx : z ≤ x + off := by
      simp only [addOddAux, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact le_rfl
      · exact hpw'.1 z hz'
    have hxb : x < b := hlt x (by simp)
    omega

private lemma subOddAux_desc_pairwise_gt (off : ℕ) (L : List ℕ)
    (hpw : L.Pairwise (· ≥ ·))
    (hge : ∀ x ∈ L, off + 2 * L.length ≤ x) :
    (subOddAux off L).Pairwise (· > ·) := by
  induction L generalizing off with
  | nil => simp [subOddAux]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    simp only [subOddAux, List.pairwise_cons]
    have hxs_ge : ∀ y ∈ xs, (off + 2) + 2 * xs.length ≤ y := by
      intro y hy
      have := hge y (by simp [hy])
      simp only [List.length_cons] at this
      omega
    have hxs_pw := ih (off + 2) hpw.2 hxs_ge
    refine ⟨?_, hxs_pw⟩
    cases xs with
    | nil => simp [subOddAux]
    | cons y ys =>
      intro z hz
      have hzy : y - (off + 2) ≥ z := by
        simp only [subOddAux, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_rfl
        · rw [subOddAux, List.pairwise_cons] at hxs_pw
          exact le_of_lt (hxs_pw.1 z hz')
      have hxy : x ≥ y := hpw.1 y (by simp)
      have hy_ge : (off + 2) + 2 * (ys.length + 1) ≤ y := hxs_ge y (by simp)
      omega

private lemma subOddAux_desc_mem_props (off : ℕ) (L : List ℕ)
    (hoff : off % 2 = 1) (hodd : ∀ x ∈ L, x % 2 = 1)
    (hge : ∀ x ∈ L, off + 2 * L.length ≤ x) :
    ∀ z ∈ subOddAux off L, z % 2 = 0 ∧ 2 ≤ z := by
  induction L generalizing off with
  | nil => simp [subOddAux]
  | cons x xs ih =>
    simp only [subOddAux, List.mem_cons]
    rintro z (rfl | hz)
    · have hx := hodd x (by simp)
      have hgx := hge x (by simp)
      simp only [List.length_cons] at hgx
      omega
    · have hxs_ge : ∀ y ∈ xs, (off + 2) + 2 * xs.length ≤ y := by
        intro y hy
        have := hge y (by simp [hy])
        simp only [List.length_cons] at this
        omega
      exact ih (off + 2) (by omega) (fun y hy => hodd y (by simp [hy])) hxs_ge z hz

private lemma subOddAux_desc_lt_of_le (off b : ℕ) (L : List ℕ)
    (hle : ∀ x ∈ L, x ≤ b) (hoff : 1 ≤ off)
    (hge : ∀ x ∈ L, off + 2 * L.length ≤ x) :
    ∀ z ∈ subOddAux off L, z < b := by
  induction L generalizing off with
  | nil => simp [subOddAux]
  | cons x xs ih =>
    simp only [subOddAux, List.mem_cons]
    rintro z (rfl | hz)
    · have hxb := hle x (by simp)
      have hgx := hge x (by simp)
      simp only [List.length_cons] at hgx
      omega
    · have hxs_ge : ∀ y ∈ xs, (off + 2) + 2 * xs.length ≤ y := by
        intro y hy
        have := hge y (by simp [hy])
        simp only [List.length_cons] at this
        omega
      exact ih (off + 2) (fun y hy => hle y (by simp [hy])) (by omega) hxs_ge z hz

-- Helper: unique sorted list for Multiset
private lemma list_eq_of_perm_pairwise_le {L1 L2 : List ℕ}
    (h1 : L1.Pairwise (· ≤ ·)) (h2 : L2.Pairwise (· ≤ ·)) (hp : L1.Perm L2) : L1 = L2 :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b) h1 h2 hp

private lemma list_eq_of_perm_pairwise_ge {L1 L2 : List ℕ}
    (h1 : L1.Pairwise (· ≥ ·)) (h2 : L2.Pairwise (· ≥ ·)) (hp : L1.Perm L2) : L1 = L2 :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm b a) h1 h2 hp

private lemma sort_eq_of_pairwise_le {s : Multiset ℕ} {L : List ℕ}
    (hL : (L : Multiset ℕ) = s) (hpw : L.Pairwise (· ≤ ·)) :
    s.sort (· ≤ ·) = L := by
  apply list_eq_of_perm_pairwise_le (s.pairwise_sort (· ≤ ·)) hpw
  rw [← Multiset.coe_eq_coe, s.sort_eq (· ≤ ·), hL]

private lemma sort_eq_of_pairwise_ge {s : Multiset ℕ} {L : List ℕ}
    (hL : (L : Multiset ℕ) = s) (hpw : L.Pairwise (· ≥ ·)) :
    s.sort (· ≥ ·) = L := by
  apply list_eq_of_perm_pairwise_ge (s.pairwise_sort (· ≥ ·)) hpw
  rw [← Multiset.coe_eq_coe, s.sort_eq (· ≥ ·), hL]

private lemma pairwise_lt_of_le_nodup {L : List ℕ} (hle : L.Pairwise (· ≤ ·)) (hnd : L.Nodup) :
    L.Pairwise (· < ·) :=
  (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

private lemma pairwise_gt_of_ge_nodup {L : List ℕ} (hge : L.Pairwise (· ≥ ·)) (hnd : L.Nodup) :
    L.Pairwise (· > ·) :=
  (hge.and hnd).imp (fun h => lt_of_le_of_ne h.1 (Ne.symm h.2))

private lemma cardB_eq {n k : ℕ} (hk : 1 ≤ k) :
    cardB n k = if k * k ≤ n then oddRC 1 k (n - k * k) else 0 := by
  classical
  have hsum_ge : ∀ q : ParK n 1 k, k * k ≤ n := fun q => by
    let E := (evenParts q.1.1).sort (· ≤ ·)
    have hElen : E.length = k := by rw [Multiset.length_sort]; exact q.2
    have hEnodup : E.Nodup := by
      have hnd : (evenParts q.1.1).Nodup := q.1.2.2
      rw [← (evenParts q.1.1).sort_eq (· ≤ ·)] at hnd
      exact Multiset.coe_nodup.mp hnd
    have hEpw : E.Pairwise (· < ·) := pairwise_lt_of_le_nodup ((evenParts q.1.1).pairwise_sort (· ≤ ·)) hEnodup
    have hEev : ∀ x ∈ E, x % 2 = 0 := fun x hx => by
      have hm : x ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr hx
      exact (Multiset.mem_filter.mp hm).2
    have hEge2 : ∀ x ∈ E, 2 ≤ x := fun x hx => by
      have hm : x ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr hx
      have hp := q.1.1.parts_pos (Multiset.mem_filter.mp hm).1
      have he := (Multiset.mem_filter.mp hm).2
      omega
    have hEbnd := pairwise_strict_even_bound 1 E hEpw hEev hEge2
    have hEsum := subOddAux_sum_one E (fun i hi => by have := hEbnd i hi; omega)
    have hle : E.sum ≤ n := by
      have h1 := congrArg Multiset.sum (even_add_odd q.1.1)
      rw [Multiset.sum_add, q.1.1.parts_sum, ← (evenParts q.1.1).sort_eq (· ≤ ·), Multiset.sum_coe] at h1
      change E.sum + (oddParts q.1.1).sum = n at h1
      omega
    rw [hElen] at hEsum
    omega
  by_cases hkn : k * k ≤ n
  · simp only [hkn, ↓reduceIte]
    let toFun : ParK n 1 k → OddRC 1 k (n - k * k) := fun q =>
      let E := (evenParts q.1.1).sort (· ≤ ·)
      let O := (oddParts q.1.1).sort (· ≤ ·)
      have hElen : E.length = k := by rw [Multiset.length_sort]; exact q.2
      have hEnodup : E.Nodup := by
        have hnd : (evenParts q.1.1).Nodup := q.1.2.2
        rw [← (evenParts q.1.1).sort_eq (· ≤ ·)] at hnd
        exact Multiset.coe_nodup.mp hnd
      have hEpw : E.Pairwise (· < ·) := pairwise_lt_of_le_nodup ((evenParts q.1.1).pairwise_sort (· ≤ ·)) hEnodup
      have hEev : ∀ x ∈ E, x % 2 = 0 := fun x hx => by
        have hm : x ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr hx
        exact (Multiset.mem_filter.mp hm).2
      have hEge2 : ∀ x ∈ E, 2 ≤ x := fun x hx => by
        have hm : x ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr hx
        have hp := q.1.1.parts_pos (Multiset.mem_filter.mp hm).1
        have he := (Multiset.mem_filter.mp hm).2
        omega
      have hEbnd := pairwise_strict_even_bound 1 E hEpw hEev hEge2
      have hEsum := subOddAux_sum_one E (fun i hi => by have := hEbnd i hi; omega)
      have hsub_props := subOddAux_mem_props 1 E (by decide) hEpw hEev hEge2
      ⟨⟨((O ++ subOddAux 1 E : List ℕ) : Multiset ℕ),
        fun {a} ha => by
          rw [Multiset.mem_coe, List.mem_append] at ha
          rcases ha with haO | haE
          · have hm : a ∈ oddParts q.1.1 := by rw [← (oddParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr haO
            exact q.1.1.parts_pos (Multiset.mem_filter.mp hm).1
          · exact (hsub_props a haE).2,
        by
          rw [Multiset.sum_coe, List.sum_append]
          have hEO : E.sum + O.sum = n := by
            have := congrArg Multiset.sum (even_add_odd q.1.1)
            rw [Multiset.sum_add, q.1.1.parts_sum,
                ← (evenParts q.1.1).sort_eq (· ≤ ·), ← (oddParts q.1.1).sort_eq (· ≤ ·),
                Multiset.sum_coe, Multiset.sum_coe] at this
            exact this
          rw [hElen] at hEsum
          omega⟩,
        fun a ha => by
          rw [Multiset.mem_coe, List.mem_append] at ha
          rcases ha with haO | haE
          · have hm : a ∈ oddParts q.1.1 := by rw [← (oddParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr haO
            have h1 := (Multiset.mem_filter.mp hm).2
            have hp := q.1.1.parts_pos (Multiset.mem_filter.mp hm).1
            omega
          · exact hsub_props a haE,
        by
          dsimp
          rw [List.length_append, subOddAux_len, hElen]
          omega⟩
    let invFun : OddRC 1 k (n - k * k) → ParK n 1 k := fun p =>
      let L := p.1.parts.sort (· ≤ ·)
      let O := L.take (L.length - k)
      let M := L.drop (L.length - k)
      have hLlen : k ≤ L.length := by rw [Multiset.length_sort]; exact p.2.2
      have hMlen : M.length = k := by simp [M]; omega
      have hLpw : L.Pairwise (· ≤ ·) := p.1.parts.pairwise_sort (· ≤ ·)
      have hMpw : M.Pairwise (· ≤ ·) := hLpw.drop
      have hModd : ∀ x ∈ M, x % 2 = 1 := fun x hx =>
        (p.2.1 x (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_drop hx))).1
      have hadd_props := addOddAux_mem_props 1 M (by decide) hModd
      have hadd_pw := addOddAux_pairwise_lt 1 M hMpw
      have hOM : ∀ a ∈ O, ∀ b ∈ M, a ≤ b := by
        intro a ha b hb
        have hsplit : L = O ++ M := (List.take_append_drop (L.length - k) L).symm
        rw [hsplit, List.pairwise_append] at hLpw
        exact hLpw.2.2 a ha b hb
      ⟨⟨⟨((O ++ addOddAux 1 M : List ℕ) : Multiset ℕ),
        fun {a} ha => by
          rw [Multiset.mem_coe, List.mem_append] at ha
          rcases ha with haO | haM
          · exact p.1.parts_pos (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take haO))
          · have := (hadd_props a haM).2; omega,
        by
          rw [Multiset.sum_coe, List.sum_append, addOddAux_sum_one, hMlen]
          have hLO : O.sum + M.sum = n - k * k := by
            have h1 := p.1.parts_sum
            rw [← p.1.parts.sort_eq (· ≤ ·), Multiset.sum_coe] at h1
            rw [← List.sum_append, List.take_append_drop]
            exact h1
          omega⟩,
        fun a ha b hb ha1 hb0 => by
          rw [Multiset.mem_coe, List.mem_append] at ha hb
          have haO : a ∈ O := by
            rcases ha with h | h
            · exact h
            · have := (hadd_props a h).1; omega
          have hbM : b ∈ addOddAux 1 M := by
            rcases hb with h | h
            · have := (p.2.1 b (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take h))).1
              omega
            · exact h
          exact addOddAux_gt_of_le 1 a M (hOM a haO) le_rfl b hbM,
        by
          rw [distinctEvens]
          have hfilt : ((O ++ addOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 = 0) =
              ((addOddAux 1 M : List ℕ) : Multiset ℕ) := by
            rw [Multiset.filter_coe, List.filter_append]
            have hO0 : O.filter (fun part => decide (part % 2 = 0)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro a ha
              have := (p.2.1 a (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take ha))).1
              simp; omega
            have hM0 : (addOddAux 1 M).filter (fun part => decide (part % 2 = 0)) = addOddAux 1 M := by
              rw [List.filter_eq_self]
              intro a ha
              have := (hadd_props a ha).1
              simp; exact this
            rw [hO0, hM0, List.nil_append]
          rw [hfilt, Multiset.coe_nodup]
          exact hadd_pw.imp (fun h => ne_of_lt h)⟩,
        by
          change (((O ++ addOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 = 0)).card = k
          have hfilt : ((O ++ addOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 = 0) =
              ((addOddAux 1 M : List ℕ) : Multiset ℕ) := by
            rw [Multiset.filter_coe, List.filter_append]
            have hO0 : O.filter (fun part => decide (part % 2 = 0)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro a ha
              have := (p.2.1 a (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take ha))).1
              simp; omega
            have hM0 : (addOddAux 1 M).filter (fun part => decide (part % 2 = 0)) = addOddAux 1 M := by
              rw [List.filter_eq_self]
              intro a ha
              have := (hadd_props a ha).1
              simp; exact this
            rw [hO0, hM0, List.nil_append]
          rw [hfilt, Multiset.coe_card, addOddAux_len, hMlen]⟩
    have hleft : Function.LeftInverse invFun toFun := by
      intro q
      apply Subtype.ext; apply Subtype.ext; apply Nat.Partition.ext
      let E := (evenParts q.1.1).sort (· ≤ ·)
      let O := (oddParts q.1.1).sort (· ≤ ·)
      have hElen : E.length = k := by rw [Multiset.length_sort]; exact q.2
      have hEnodup : E.Nodup := by
        have hnd : (evenParts q.1.1).Nodup := q.1.2.2
        rw [← (evenParts q.1.1).sort_eq (· ≤ ·)] at hnd
        exact Multiset.coe_nodup.mp hnd
      have hEpw : E.Pairwise (· < ·) := pairwise_lt_of_le_nodup ((evenParts q.1.1).pairwise_sort (· ≤ ·)) hEnodup
      have hEev : ∀ x ∈ E, x % 2 = 0 := fun x hx => by
        have hm : x ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr hx
        exact (Multiset.mem_filter.mp hm).2
      have hEge2 : ∀ x ∈ E, 2 ≤ x := fun x hx => by
        have hm : x ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr hx
        have hp := q.1.1.parts_pos (Multiset.mem_filter.mp hm).1
        have he := (Multiset.mem_filter.mp hm).2
        omega
      have hEbnd := pairwise_strict_even_bound 1 E hEpw hEev hEge2
      have hpw_app : (O ++ subOddAux 1 E).Pairwise (· ≤ ·) := by
        rw [List.pairwise_append]
        refine ⟨(oddParts q.1.1).pairwise_sort (· ≤ ·), subOddAux_pairwise_le 1 E hEpw hEev hEge2, ?_⟩
        intro a ha z hz
        have ha_mem : a ∈ oddParts q.1.1 := by rw [← (oddParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr ha
        have ha_p := (Multiset.mem_filter.mp ha_mem).1
        have ha_odd := (Multiset.mem_filter.mp ha_mem).2
        have hgt : ∀ y ∈ E, a < y := fun y hy => by
          have hy_mem : y ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr hy
          exact q.1.2.1 a ha_p y (Multiset.mem_filter.mp hy_mem).1 (by omega) (Multiset.mem_filter.mp hy_mem).2
        have := subOddAux_ge_of_gt 1 a E hEpw hEev hEge2 hgt z hz
        omega
      have hsort : (toFun q).1.parts.sort (· ≤ ·) = O ++ subOddAux 1 E :=
        sort_eq_of_pairwise_le rfl hpw_app
      have hlen : (O ++ subOddAux 1 E).length - k = O.length := by
        rw [List.length_append, subOddAux_len, hElen]; omega
      change (((toFun q).1.parts.sort (· ≤ ·)).take (((toFun q).1.parts.sort (· ≤ ·)).length - k) ++
        addOddAux 1 (((toFun q).1.parts.sort (· ≤ ·)).drop (((toFun q).1.parts.sort (· ≤ ·)).length - k)) : Multiset ℕ) =
        q.1.1.parts
      rw [hsort, hlen, List.take_left, List.drop_left,
          addOddAux_subOddAux 1 E (fun i hi => by have := hEbnd i hi; omega),
          ← Multiset.coe_add, (oddParts q.1.1).sort_eq (· ≤ ·), (evenParts q.1.1).sort_eq (· ≤ ·),
          add_comm, even_add_odd]
    have hright : Function.RightInverse invFun toFun := by
      intro p
      apply Subtype.ext; apply Nat.Partition.ext
      let L := p.1.parts.sort (· ≤ ·)
      let O := L.take (L.length - k)
      let M := L.drop (L.length - k)
      have hLpw : L.Pairwise (· ≤ ·) := p.1.parts.pairwise_sort (· ≤ ·)
      have hMpw : M.Pairwise (· ≤ ·) := hLpw.drop
      have hOpw : O.Pairwise (· ≤ ·) := hLpw.take
      have hModd : ∀ x ∈ M, x % 2 = 1 := fun x hx =>
        (p.2.1 x (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_drop hx))).1
      have hadd_props := addOddAux_mem_props 1 M (by decide) hModd
      have hadd_pw := addOddAux_pairwise_lt 1 M hMpw
      have hEfilt : evenParts (invFun p).1.1 = ((addOddAux 1 M : List ℕ) : Multiset ℕ) := by
        change (((O ++ addOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 = 0)) = _
        rw [Multiset.filter_coe, List.filter_append]
        have hO0 : O.filter (fun part => decide (part % 2 = 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          have := (p.2.1 a (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take ha))).1
          simp; omega
        have hM0 : (addOddAux 1 M).filter (fun part => decide (part % 2 = 0)) = addOddAux 1 M := by
          rw [List.filter_eq_self]
          intro a ha; have := (hadd_props a ha).1; simp; exact this
        rw [hO0, hM0, List.nil_append]
      have hOfilt : oddParts (invFun p).1.1 = ((O : List ℕ) : Multiset ℕ) := by
        change (((O ++ addOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 ≠ 0)) = _
        rw [Multiset.filter_coe, List.filter_append]
        have hO0 : O.filter (fun part => decide (part % 2 ≠ 0)) = O := by
          rw [List.filter_eq_self]
          intro a ha
          have := (p.2.1 a (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take ha))).1
          simp; omega
        have hM0 : (addOddAux 1 M).filter (fun part => decide (part % 2 ≠ 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha; have := (hadd_props a ha).1; simp; omega
        rw [hO0, hM0, List.append_nil]
      have hEsort : (evenParts (invFun p).1.1).sort (· ≤ ·) = addOddAux 1 M :=
        sort_eq_of_pairwise_le hEfilt.symm (hadd_pw.imp le_of_lt)
      have hOsort : (oddParts (invFun p).1.1).sort (· ≤ ·) = O :=
        sort_eq_of_pairwise_le hOfilt.symm hOpw
      change (((oddParts (invFun p).1.1).sort (· ≤ ·) ++ subOddAux 1 ((evenParts (invFun p).1.1).sort (· ≤ ·)) : List ℕ) : Multiset ℕ) =
        p.1.parts
      rw [hOsort, hEsort, subOddAux_addOddAux, List.take_append_drop, p.1.parts.sort_eq (· ≤ ·)]
    exact Nat.card_congr ⟨toFun, invFun, hleft, hright⟩
  · simp only [hkn, ↓reduceIte]
    have hempty : IsEmpty (ParK n 1 k) := ⟨fun q => hkn (hsum_ge q)⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

-- Exact bijection: cardA n k = oddRC (2 * k + 1) k (n + k * k) (for k >= 1)
private lemma cardA_eq {n k : ℕ} (hk : 1 ≤ k) :
    cardA n k = oddRC (2 * k + 1) k (n + k * k) := by
  classical
  let toFun : ParK n 0 k → OddRC (2 * k + 1) k (n + k * k) := fun q =>
    let E := (evenParts q.1.1).sort (· ≥ ·)
    let O := (oddParts q.1.1).sort (· ≥ ·)
    have hElen : E.length = k := by rw [Multiset.length_sort]; exact q.2
    have hEnodup : E.Nodup := by
      have hnd : (evenParts q.1.1).Nodup := q.1.2.2
      rw [← (evenParts q.1.1).sort_eq (· ≥ ·)] at hnd
      exact Multiset.coe_nodup.mp hnd
    have hEpw : E.Pairwise (· > ·) := pairwise_gt_of_ge_nodup ((evenParts q.1.1).pairwise_sort (· ≥ ·)) hEnodup
    have hEev : ∀ x ∈ E, x % 2 = 0 := fun x hx => by
      have hm : x ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr hx
      exact (Multiset.mem_filter.mp hm).2
    have hEge2 : ∀ x ∈ E, 2 ≤ x := fun x hx => by
      have hm : x ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr hx
      have hp := q.1.1.parts_pos (Multiset.mem_filter.mp hm).1
      have he := (Multiset.mem_filter.mp hm).2
      omega
    have hadd_props := addOddAux_desc_mem_ge 1 E (by decide) hEpw hEev hEge2
    ⟨⟨((O ++ addOddAux 1 E : List ℕ) : Multiset ℕ),
      fun {a} ha => by
        rw [Multiset.mem_coe, List.mem_append] at ha
        rcases ha with haO | haE
        · have hm : a ∈ oddParts q.1.1 := by rw [← (oddParts q.1.1).sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr haO
          exact q.1.1.parts_pos (Multiset.mem_filter.mp hm).1
        · have := (hadd_props a haE).2; omega,
      by
        rw [Multiset.sum_coe, List.sum_append, addOddAux_sum_one, hElen]
        have hEO : E.sum + O.sum = n := by
          have := congrArg Multiset.sum (even_add_odd q.1.1)
          rw [Multiset.sum_add, q.1.1.parts_sum,
              ← (evenParts q.1.1).sort_eq (· ≥ ·), ← (oddParts q.1.1).sort_eq (· ≥ ·),
              Multiset.sum_coe, Multiset.sum_coe] at this
          exact this
        omega⟩,
      fun a ha => by
        rw [Multiset.mem_coe, List.mem_append] at ha
        rcases ha with haO | haE
        · have hm : a ∈ oddParts q.1.1 := by rw [← (oddParts q.1.1).sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr haO
          have ha_p := (Multiset.mem_filter.mp hm).1
          have ha_odd := (Multiset.mem_filter.mp hm).2
          have hEne : E ≠ [] := by intro h0; rw [h0] at hElen; simp at hElen; omega
          obtain ⟨e0, erest, hEcons⟩ := List.exists_cons_of_ne_nil hEne
          have he0_mem : e0 ∈ evenParts q.1.1 := by
            rw [← (evenParts q.1.1).sort_eq (· ≥ ·)]
            exact Multiset.mem_coe.mpr (by rw [show (evenParts q.1.1).sort (· ≥ ·) = E from rfl, hEcons]; simp)
          have hlt : e0 < a := q.1.2.1 e0 (Multiset.mem_filter.mp he0_mem).1 a ha_p (Multiset.mem_filter.mp he0_mem).2 (by omega)
          have he0_ge : 1 + 2 * E.length ≤ e0 + 1 := (hadd_props (e0 + 1) (by rw [hEcons]; simp [addOddAux])).2
          rw [hElen] at he0_ge
          omega
        · have ⟨h1, h2⟩ := hadd_props a haE
          rw [hElen] at h2
          exact ⟨h1, by omega⟩,
      by
        dsimp
        rw [List.length_append, addOddAux_len, hElen]
        omega⟩
  let invFun : OddRC (2 * k + 1) k (n + k * k) → ParK n 0 k := fun p =>
    let L := p.1.parts.sort (· ≥ ·)
    let O := L.take (L.length - k)
    let M := L.drop (L.length - k)
    have hLlen : k ≤ L.length := by rw [Multiset.length_sort]; exact p.2.2
    have hMlen : M.length = k := by simp [M]; omega
    have hLpw : L.Pairwise (· ≥ ·) := p.1.parts.pairwise_sort (· ≥ ·)
    have hMpw : M.Pairwise (· ≥ ·) := hLpw.drop
    have hModd : ∀ x ∈ M, x % 2 = 1 := fun x hx =>
      (p.2.1 x (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_drop hx))).1
    have hMge : ∀ x ∈ M, 1 + 2 * M.length ≤ x := fun x hx => by
      have := (p.2.1 x (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_drop hx))).2
      rw [hMlen]; omega
    have hsub_props := subOddAux_desc_mem_props 1 M (by decide) hModd hMge
    have hsub_pw := subOddAux_desc_pairwise_gt 1 M hMpw hMge
    have hOM : ∀ a ∈ O, ∀ b ∈ M, b ≤ a := by
      intro a ha b hb
      have hsplit : L = O ++ M := (List.take_append_drop (L.length - k) L).symm
      rw [hsplit, List.pairwise_append] at hLpw
      exact hLpw.2.2 a ha b hb
    ⟨⟨⟨((O ++ subOddAux 1 M : List ℕ) : Multiset ℕ),
      fun {a} ha => by
        rw [Multiset.mem_coe, List.mem_append] at ha
        rcases ha with haO | haM
        · exact p.1.parts_pos (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take haO))
        · have := (hsub_props a haM).2; omega,
      by
        rw [Multiset.sum_coe, List.sum_append]
        have hMsum := subOddAux_sum_one M (fun i hi => by
          have := hMge M[i] (List.getElem_mem hi)
          omega)
        have hLO : O.sum + M.sum = n + k * k := by
          have h1 := p.1.parts_sum
          rw [← p.1.parts.sort_eq (· ≥ ·), Multiset.sum_coe] at h1
          rw [← List.sum_append, List.take_append_drop]
          exact h1
        rw [hMlen] at hMsum
        omega⟩,
      fun a ha b hb ha0 hb1 => by
        rw [Multiset.mem_coe, List.mem_append] at ha hb
        have haM : a ∈ subOddAux 1 M := by
          rcases ha with h | h
          · have := (p.2.1 a (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take h))).1
            omega
          · exact h
        have hbO : b ∈ O := by
          rcases hb with h | h
          · exact h
          · have := (hsub_props b h).1; omega
        exact subOddAux_desc_lt_of_le 1 b M (hOM b hbO) le_rfl hMge a haM,
      by
        rw [distinctEvens]
        have hfilt : ((O ++ subOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 = 0) =
            ((subOddAux 1 M : List ℕ) : Multiset ℕ) := by
          rw [Multiset.filter_coe, List.filter_append]
          have hO0 : O.filter (fun part => decide (part % 2 = 0)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha
            have := (p.2.1 a (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take ha))).1
            simp; omega
          have hM0 : (subOddAux 1 M).filter (fun part => decide (part % 2 = 0)) = subOddAux 1 M := by
            rw [List.filter_eq_self]
            intro a ha; have := (hsub_props a ha).1; simp; exact this
          rw [hO0, hM0, List.nil_append]
        rw [hfilt, Multiset.coe_nodup]
        exact hsub_pw.imp (fun h => ne_of_gt h)⟩,
      by
        change (((O ++ subOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 = 0)).card = k
        have hfilt : ((O ++ subOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 = 0) =
            ((subOddAux 1 M : List ℕ) : Multiset ℕ) := by
          rw [Multiset.filter_coe, List.filter_append]
          have hO0 : O.filter (fun part => decide (part % 2 = 0)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha
            have := (p.2.1 a (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take ha))).1
            simp; omega
          have hM0 : (subOddAux 1 M).filter (fun part => decide (part % 2 = 0)) = subOddAux 1 M := by
            rw [List.filter_eq_self]
            intro a ha; have := (hsub_props a ha).1; simp; exact this
          rw [hO0, hM0, List.nil_append]
        rw [hfilt, Multiset.coe_card, subOddAux_len, hMlen]⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro q
    apply Subtype.ext; apply Subtype.ext; apply Nat.Partition.ext
    let E := (evenParts q.1.1).sort (· ≥ ·)
    let O := (oddParts q.1.1).sort (· ≥ ·)
    have hElen : E.length = k := by rw [Multiset.length_sort]; exact q.2
    have hEnodup : E.Nodup := by
      have hnd : (evenParts q.1.1).Nodup := q.1.2.2
      rw [← (evenParts q.1.1).sort_eq (· ≥ ·)] at hnd
      exact Multiset.coe_nodup.mp hnd
    have hEpw : E.Pairwise (· > ·) := pairwise_gt_of_ge_nodup ((evenParts q.1.1).pairwise_sort (· ≥ ·)) hEnodup
    have hEev : ∀ x ∈ E, x % 2 = 0 := fun x hx => by
      have hm : x ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr hx
      exact (Multiset.mem_filter.mp hm).2
    have hpw_app : (O ++ addOddAux 1 E).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨(oddParts q.1.1).pairwise_sort (· ≥ ·), addOddAux_desc_pairwise_ge 1 E hEpw hEev, ?_⟩
      intro a ha z hz
      have ha_mem : a ∈ oddParts q.1.1 := by rw [← (oddParts q.1.1).sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr ha
      have ha_p := (Multiset.mem_filter.mp ha_mem).1
      have ha_odd := (Multiset.mem_filter.mp ha_mem).2
      have hlt : ∀ y ∈ E, y < a := fun y hy => by
        have hy_mem : y ∈ evenParts q.1.1 := by rw [← (evenParts q.1.1).sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr hy
        exact q.1.2.1 y (Multiset.mem_filter.mp hy_mem).1 a ha_p (Multiset.mem_filter.mp hy_mem).2 (by omega)
      exact addOddAux_desc_le_of_lt 1 a E hEpw hEev hlt rfl z hz
    have hsort : (toFun q).1.parts.sort (· ≥ ·) = O ++ addOddAux 1 E :=
      sort_eq_of_pairwise_ge rfl hpw_app
    have hlen : (O ++ addOddAux 1 E).length - k = O.length := by
      rw [List.length_append, addOddAux_len, hElen]; omega
    change (((toFun q).1.parts.sort (· ≥ ·)).take (((toFun q).1.parts.sort (· ≥ ·)).length - k) ++
      subOddAux 1 (((toFun q).1.parts.sort (· ≥ ·)).drop (((toFun q).1.parts.sort (· ≥ ·)).length - k)) : Multiset ℕ) =
      q.1.1.parts
    rw [hsort, hlen, List.take_left, List.drop_left, subOddAux_addOddAux,
        ← Multiset.coe_add, (oddParts q.1.1).sort_eq (· ≥ ·), (evenParts q.1.1).sort_eq (· ≥ ·),
        add_comm, even_add_odd]
  have hright : Function.RightInverse invFun toFun := by
    intro p
    apply Subtype.ext; apply Nat.Partition.ext
    let L := p.1.parts.sort (· ≥ ·)
    let O := L.take (L.length - k)
    let M := L.drop (L.length - k)
    have hLlen : k ≤ L.length := by rw [Multiset.length_sort]; exact p.2.2
    have hMlen : M.length = k := by simp [M]; omega
    have hLpw : L.Pairwise (· ≥ ·) := p.1.parts.pairwise_sort (· ≥ ·)
    have hMpw : M.Pairwise (· ≥ ·) := hLpw.drop
    have hOpw : O.Pairwise (· ≥ ·) := hLpw.take
    have hModd : ∀ x ∈ M, x % 2 = 1 := fun x hx =>
      (p.2.1 x (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_drop hx))).1
    have hMge : ∀ x ∈ M, 1 + 2 * M.length ≤ x := fun x hx => by
      have := (p.2.1 x (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_drop hx))).2
      rw [hMlen]; omega
    have hsub_props := subOddAux_desc_mem_props 1 M (by decide) hModd hMge
    have hsub_pw := subOddAux_desc_pairwise_gt 1 M hMpw hMge
    have hEfilt : evenParts (invFun p).1.1 = ((subOddAux 1 M : List ℕ) : Multiset ℕ) := by
      change (((O ++ subOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 = 0)) = _
      rw [Multiset.filter_coe, List.filter_append]
      have hO0 : O.filter (fun part => decide (part % 2 = 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        have := (p.2.1 a (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take ha))).1
        simp; omega
      have hM0 : (subOddAux 1 M).filter (fun part => decide (part % 2 = 0)) = subOddAux 1 M := by
        rw [List.filter_eq_self]
        intro a ha; have := (hsub_props a ha).1; simp; exact this
      rw [hO0, hM0, List.nil_append]
    have hOfilt : oddParts (invFun p).1.1 = ((O : List ℕ) : Multiset ℕ) := by
      change (((O ++ subOddAux 1 M : List ℕ) : Multiset ℕ).filter (fun part => part % 2 ≠ 0)) = _
      rw [Multiset.filter_coe, List.filter_append]
      have hO0 : O.filter (fun part => decide (part % 2 ≠ 0)) = O := by
        rw [List.filter_eq_self]
        intro a ha
        have := (p.2.1 a (by rw [← p.1.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take ha))).1
        simp; omega
      have hM0 : (subOddAux 1 M).filter (fun part => decide (part % 2 ≠ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha; have := (hsub_props a ha).1; simp; omega
      rw [hO0, hM0, List.append_nil]
    have hEsort : (evenParts (invFun p).1.1).sort (· ≥ ·) = subOddAux 1 M :=
      sort_eq_of_pairwise_ge hEfilt.symm (hsub_pw.imp le_of_lt)
    have hOsort : (oddParts (invFun p).1.1).sort (· ≥ ·) = O :=
      sort_eq_of_pairwise_ge hOfilt.symm hOpw
    change (((oddParts (invFun p).1.1).sort (· ≥ ·) ++ addOddAux 1 ((evenParts (invFun p).1.1).sort (· ≥ ·)) : List ℕ) : Multiset ℕ) =
      p.1.parts
    rw [hOsort, hEsort,
        addOddAux_subOddAux 1 M (fun i hi => by have := hMge M[i] (List.getElem_mem hi); omega),
        List.take_append_drop, p.1.parts.sort_eq (· ≥ ·)]
  exact Nat.card_congr ⟨toFun, invFun, hleft, hright⟩

-- Part 2c: Small corollaries on cardB and cardA

private lemma cardB_one {n : ℕ} (hn : 2 ≤ n) : cardB n 1 = oddCount (n - 1) := by
  rw [cardB_eq le_rfl]
  simp only [Nat.one_mul, show 1 ≤ n by omega, ↓reduceIte, oddCount, oddR]
  let e : OddRC 1 1 (n - 1) ≃ OddRC 1 0 (n - 1) :=
    { toFun := fun p => ⟨p.1, p.2.1, Nat.zero_le _⟩
      invFun := fun p => ⟨p.1, p.2.1, by
        by_contra hlt
        have h0 : p.1.parts = 0 := Multiset.card_eq_zero.mp (by omega)
        have hs := p.1.parts_sum; rw [h0] at hs; simp at hs; omega⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact Nat.card_congr e

private lemma cardB_two_ge {n : ℕ} (hn : 6 ≤ n) : oddCount (n - 4) ≤ cardB n 2 + 1 := by
  classical
  rw [cardB_eq (by omega)]
  simp only [show 2 * 2 ≤ n by omega, ↓reduceIte, oddCount, oddR]
  let e : OddRC 1 0 (n - 4) ≃ OddRC 1 2 (n - 4) ⊕ {p : OddRC 1 0 (n - 4) // p.1.parts.card < 2} :=
    { toFun := fun p =>
        if h : 2 ≤ p.1.parts.card then Sum.inl ⟨p.1, p.2.1, h⟩
        else Sum.inr ⟨p, by omega⟩
      invFun := fun s =>
        match s with
        | Sum.inl p => ⟨p.1, p.2.1, Nat.zero_le _⟩
        | Sum.inr p => p.1
      left_inv := fun p => by by_cases h : 2 ≤ p.1.parts.card <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl p => simp [p.2.2]
        | inr p =>
          have h : ¬ (2 ≤ p.1.1.parts.card) := by have := p.2; omega
          simp [h] }
  have hsub : Subsingleton {p : OddRC 1 0 (n - 4) // p.1.parts.card < 2} := ⟨fun p1 p2 => by
    have hcard1 : p1.1.1.parts.card = 1 := by
      have := p1.2
      by_contra hne
      have h0 : p1.1.1.parts = 0 := Multiset.card_eq_zero.mp (by omega)
      have hs := p1.1.1.parts_sum; rw [h0] at hs; simp at hs; omega
    have hcard2 : p2.1.1.parts.card = 1 := by
      have := p2.2
      by_contra hne
      have h0 : p2.1.1.parts = 0 := Multiset.card_eq_zero.mp (by omega)
      have hs := p2.1.1.parts_sum; rw [h0] at hs; simp at hs; omega
    obtain ⟨a1, ha1⟩ := Multiset.card_eq_one.mp hcard1
    obtain ⟨a2, ha2⟩ := Multiset.card_eq_one.mp hcard2
    have hs1 := p1.1.1.parts_sum; rw [ha1, Multiset.sum_singleton] at hs1
    have hs2 := p2.1.1.parts_sum; rw [ha2, Multiset.sum_singleton] at hs2
    apply Subtype.ext; apply Subtype.ext; apply Nat.Partition.ext
    rw [ha1, ha2, hs1, hs2]⟩
  have hle1 : Nat.card {p : OddRC 1 0 (n - 4) // p.1.parts.card < 2} ≤ 1 := by
    have h1 := Nat.card_le_card_of_injective (fun _ : {p : OddRC 1 0 (n - 4) // p.1.parts.card < 2} => ())
      (fun a b _ => hsub.elim a b)
    simpa [Nat.card_unique] using h1
  rw [show 2 * 2 = 4 by rfl, oddRC, oddRC, Nat.card_congr e, Nat.card_sum]
  omega

private lemma cardA_one {n : ℕ} (hn : 2 ≤ n) : cardA n 1 = oddR 3 (n + 1) := by
  rw [cardA_eq le_rfl]
  change oddRC 3 1 (n + 1) = oddRC 3 0 (n + 1)
  let e : OddRC 3 1 (n + 1) ≃ OddRC 3 0 (n + 1) :=
    { toFun := fun p => ⟨p.1, p.2.1, Nat.zero_le _⟩
      invFun := fun p => ⟨p.1, p.2.1, by
        by_contra hlt
        have h0 : p.1.parts = 0 := Multiset.card_eq_zero.mp (by omega)
        have hs := p.1.parts_sum; rw [h0] at hs; simp at hs⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact Nat.card_congr e

private lemma oddRC_le_oddR (r c n : ℕ) : oddRC r c n ≤ oddR r n :=
  Nat.card_le_card_of_injective (fun p : OddRC r c n => (⟨p.1, p.2.1, Nat.zero_le _⟩ : OddRC r 0 n))
    (fun _ _ h => Subtype.ext (congrArg (fun x : OddRC r 0 n => x.1) h))

private lemma cardA_zero_of_gt {n k : ℕ} (hk : 1 ≤ k) (hgt : n < k * k) : cardA n k = 0 := by
  rw [cardA_eq hk]
  have hempty : IsEmpty (OddRC (2 * k + 1) k (n + k * k)) := ⟨fun p => by
    have hsum : (2 * k + 1) * p.1.parts.card ≤ p.1.parts.sum := by
      have h : ∀ s : Multiset ℕ, (∀ a ∈ s, 2 * k + 1 ≤ a) → (2 * k + 1) * s.card ≤ s.sum := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          rw [Multiset.card_cons, Multiset.sum_cons]
          have ha := hs a (Multiset.mem_cons_self a t)
          have ht := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
          nlinarith
      exact h p.1.parts (fun a ha => (p.2.1 a ha).2)
    have hcard := p.2.2
    have hps := p.1.parts_sum
    nlinarith⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

-- Part 3: Shifted packing on OddRC for all k >= 1

private def castOddRC {r c n m : ℕ} (h : n = m) (p : OddRC r c n) : OddRC r c m :=
  ⟨⟨p.1.parts, p.1.parts_pos, h ▸ p.1.parts_sum⟩, p.2⟩

private lemma castOddRC_inj {r c n m : ℕ} (h : n = m) :
    Function.Injective (castOddRC (r := r) (c := c) h) := fun p1 p2 heq => by
  apply Subtype.ext; apply Nat.Partition.ext
  exact congrArg (fun x : OddRC r c m => x.1.parts) heq

private lemma list_map_sub_sum (c : ℕ) (A : List ℕ) (hge : ∀ x ∈ A, c ≤ x) :
    (A.map (fun x => x - c)).sum + c * A.length = A.sum := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := hge x (by simp)
    have hxs := ih (fun y hy => hge y (by simp [hy]))
    have hm : c * (xs.length + 1) = c + c * xs.length := by ring
    omega

private lemma subConst_injective_on_oddRC {n k : ℕ} (hk : 1 ≤ k) (hkn : k * k ≤ n) :
    ∃ f : OddRC (2 * k + 1) k (n + k * k) → OddRC 1 k (n - k * k),
      Function.Injective f ∧ ∀ p, (f p).1.parts.count 1 ≤ k := by
  classical
  let f : OddRC (2 * k + 1) k (n + k * k) → OddRC 1 k (n - k * k) := fun p =>
    let L := p.1.parts.sort (· ≤ ·)
    let A := L.take k
    let R := L.drop k
    have hLlen : k ≤ L.length := by rw [Multiset.length_sort]; exact p.2.2
    have hAlen : A.length = k := by simp [A]; omega
    have hAge : ∀ x ∈ A, 2 * k + 1 ≤ x := fun x hx =>
      (p.2.1 x (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take hx))).2
    ⟨⟨((A.map (fun x => x - 2 * k) ++ R : List ℕ) : Multiset ℕ),
      fun {a} ha => by
        rw [Multiset.mem_coe, List.mem_append] at ha
        rcases ha with haA | haR
        · rw [List.mem_map] at haA
          obtain ⟨x, hx, rfl⟩ := haA
          have := hAge x hx; omega
        · exact p.1.parts_pos (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_drop haR)),
      by
        rw [Multiset.sum_coe, List.sum_append]
        have hAsum := list_map_sub_sum (2 * k) A (fun x hx => by have := hAge x hx; omega)
        have hLR : A.sum + R.sum = n + k * k := by
          have h1 := p.1.parts_sum
          rw [← p.1.parts.sort_eq (· ≤ ·), Multiset.sum_coe] at h1
          rw [← List.sum_append, List.take_append_drop]
          exact h1
        rw [hAlen] at hAsum
        have h2k : 2 * k * k = k * k + k * k := by ring
        omega⟩,
      fun a ha => by
        rw [Multiset.mem_coe, List.mem_append] at ha
        rcases ha with haA | haR
        · rw [List.mem_map] at haA
          obtain ⟨x, hx, rfl⟩ := haA
          have ⟨hodd, hge⟩ := p.2.1 x (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take hx))
          omega
        · have ⟨hodd, hge⟩ := p.2.1 a (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_drop haR))
          exact ⟨hodd, by omega⟩,
      by
        dsimp
        rw [List.length_append, List.length_map, hAlen]
        omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro p1 p2 heq
    have hparts : (f p1).1.parts = (f p2).1.parts := congrArg (fun x => x.1.parts) heq
    let L1 := p1.1.parts.sort (· ≤ ·)
    let L2 := p2.1.parts.sort (· ≤ ·)
    have hpw1 : ((L1.take k).map (fun x => x - 2 * k) ++ L1.drop k).Pairwise (· ≤ ·) := by
      have hL := p1.1.parts.pairwise_sort (· ≤ ·)
      rw [List.pairwise_append]
      refine ⟨?_, hL.drop, ?_⟩
      · rw [List.pairwise_map]
        exact hL.take.imp (fun {a b} hab => Nat.sub_le_sub_right hab (2 * k))
      · intro a ha b hb
        rw [List.mem_map] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        change L1.Pairwise (· ≤ ·) at hL
        have hsplit : L1 = L1.take k ++ L1.drop k := (List.take_append_drop k L1).symm
        rw [hsplit, List.pairwise_append] at hL
        have hxb := hL.2.2 x hx b hb
        omega
    have hpw2 : ((L2.take k).map (fun x => x - 2 * k) ++ L2.drop k).Pairwise (· ≤ ·) := by
      have hL := p2.1.parts.pairwise_sort (· ≤ ·)
      rw [List.pairwise_append]
      refine ⟨?_, hL.drop, ?_⟩
      · rw [List.pairwise_map]
        exact hL.take.imp (fun {a b} hab => Nat.sub_le_sub_right hab (2 * k))
      · intro a ha b hb
        rw [List.mem_map] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        change L2.Pairwise (· ≤ ·) at hL
        have hsplit : L2 = L2.take k ++ L2.drop k := (List.take_append_drop k L2).symm
        rw [hsplit, List.pairwise_append] at hL
        have hxb := hL.2.2 x hx b hb
        omega
    have hperm : ((L1.take k).map (fun x => x - 2 * k) ++ L1.drop k).Perm
        ((L2.take k).map (fun x => x - 2 * k) ++ L2.drop k) := by
      rw [← Multiset.coe_eq_coe]; exact hparts
    have hlist := list_eq_of_perm_pairwise_le hpw1 hpw2 hperm
    have hlen1 : ((L1.take k).map (fun x => x - 2 * k)).length = k := by
      rw [List.length_map, List.length_take, Multiset.length_sort]; exact min_eq_left p1.2.2
    have hlen2 : ((L2.take k).map (fun x => x - 2 * k)).length = k := by
      rw [List.length_map, List.length_take, Multiset.length_sort]; exact min_eq_left p2.2.2
    have htake : (L1.take k).map (fun x => x - 2 * k) = (L2.take k).map (fun x => x - 2 * k) := by
      have h := congrArg (List.take k) hlist
      rw [List.take_left' hlen1, List.take_left' hlen2] at h
      exact h
    have hdrop : L1.drop k = L2.drop k := by
      have h := congrArg (List.drop k) hlist
      rw [List.drop_left' hlen1, List.drop_left' hlen2] at h
      exact h
    have htake_orig : L1.take k = L2.take k := by
      have hadd1 : ((L1.take k).map (fun x => x - 2 * k)).map (fun x => x + 2 * k) = L1.take k := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_map]
        have hmem : (L1.take k)[i] ∈ L1.take k := List.getElem_mem (by rw [List.length_take]; simp at hi; omega)
        have hge := (p1.2.1 _ (by rw [← p1.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take hmem))).2
        omega
      have hadd2 : ((L2.take k).map (fun x => x - 2 * k)).map (fun x => x + 2 * k) = L2.take k := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_map]
        have hmem : (L2.take k)[i] ∈ L2.take k := List.getElem_mem (by rw [List.length_take]; simp at hi; omega)
        have hge := (p2.2.1 _ (by rw [← p2.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_take hmem))).2
        omega
      rw [← hadd1, ← hadd2, htake]
    apply Subtype.ext; apply Nat.Partition.ext
    rw [← p1.1.parts.sort_eq (· ≤ ·), ← p2.1.parts.sort_eq (· ≤ ·)]
    congr 1
    change L1 = L2
    rw [← List.take_append_drop k L1, ← List.take_append_drop k L2, htake_orig, hdrop]
  · intro p
    dsimp only [f]
    rw [Multiset.coe_count, List.count_append]
    have hR0 : ((p.1.parts.sort (· ≤ ·)).drop k).count 1 = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      have hge := (p.2.1 1 (by rw [← p.1.parts.sort_eq (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.mem_of_mem_drop hmem))).2
      omega
    have hAle : (((p.1.parts.sort (· ≤ ·)).take k).map (fun x => x - 2 * k)).count 1 ≤ k := by
      calc (((p.1.parts.sort (· ≤ ·)).take k).map (fun x => x - 2 * k)).count 1
          ≤ (((p.1.parts.sort (· ≤ ·)).take k).map (fun x => x - 2 * k)).length := List.count_le_length
        _ = ((p.1.parts.sort (· ≤ ·)).take k).length := List.length_map _
        _ ≤ k := List.length_take_le k _
    omega

private lemma addOnes_inj (c0 k m : ℕ) (hc : k ≤ c0) :
    ∃ g : OddRC 1 0 m → OddRC 1 k (m + c0),
      Function.Injective g ∧ ∀ p, (g p).1.parts.count 1 = p.1.parts.count 1 + c0 := by
  let g : OddRC 1 0 m → OddRC 1 k (m + c0) := fun p =>
    ⟨⟨p.1.parts + Multiset.replicate c0 1,
      fun {a} ha => by
        rw [Multiset.mem_add] at ha
        rcases ha with ha | ha
        · exact p.1.parts_pos ha
        · rw [Multiset.mem_replicate] at ha; omega,
      by rw [Multiset.sum_add, p.1.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]⟩,
      fun a ha => by
        rw [Multiset.mem_add] at ha
        rcases ha with ha | ha
        · exact p.2.1 a ha
        · rw [Multiset.mem_replicate] at ha; omega,
      by dsimp; rw [Multiset.card_add, Multiset.card_replicate]; omega⟩
  refine ⟨g, ?_, ?_⟩
  · intro p1 p2 heq
    have hp : p1.1.parts + Multiset.replicate c0 1 = p2.1.parts + Multiset.replicate c0 1 :=
      congrArg (fun x => x.1.parts) heq
    apply Subtype.ext; apply Nat.Partition.ext
    exact add_right_cancel hp
  · intro p
    dsimp [g]
    rw [Multiset.count_add, Multiset.count_replicate_self]

private lemma cardA_shifted_pack {n k : ℕ} (hk : 1 ≤ k) :
    cardA n k + cardA n (k + 1) ≤ cardB n k := by
  classical
  by_cases hkn : k * k ≤ n
  · rw [cardB_eq hk, if_pos hkn, cardA_eq hk, cardA_eq (by omega)]
    by_cases hk1n : (k + 1) * (k + 1) ≤ n
    · obtain ⟨f1, hf1_inj, hf1_cnt⟩ := subConst_injective_on_oddRC hk hkn
      obtain ⟨f2, hf2_inj, hf2_cnt⟩ := subConst_injective_on_oddRC (k := k + 1) (by omega) hk1n
      obtain ⟨g, hg_inj, hg_cnt⟩ := addOnes_inj (2 * k + 1) k (n - (k + 1) * (k + 1)) (by omega)
      have heq_sum : n - (k + 1) * (k + 1) + (2 * k + 1) = n - k * k := by
        have h1 : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
        omega
      let F : OddRC (2 * k + 1) k (n + k * k) ⊕ OddRC (2 * (k + 1) + 1) (k + 1) (n + (k + 1) * (k + 1)) →
          OddRC 1 k (n - k * k) := fun s =>
        match s with
        | Sum.inl p => f1 p
        | Sum.inr p => castOddRC heq_sum (g ⟨(f2 p).1, (f2 p).2.1, Nat.zero_le _⟩)
      have hFinj : Function.Injective F := by
        intro s1 s2 heq
        cases s1 with
        | inl p1 =>
          cases s2 with
          | inl p2 => exact congrArg Sum.inl (hf1_inj heq)
          | inr p2 =>
            have h1 := hf1_cnt p1
            have h3 := hg_cnt ⟨(f2 p2).1, (f2 p2).2.1, Nat.zero_le _⟩
            have hc := congrArg (fun x : OddRC 1 k (n - k * k) => x.1.parts.count 1) heq
            dsimp [F, castOddRC] at hc
            omega
        | inr p1 =>
          cases s2 with
          | inl p2 =>
            have h1 := hf1_cnt p2
            have h3 := hg_cnt ⟨(f2 p1).1, (f2 p1).2.1, Nat.zero_le _⟩
            have hc := congrArg (fun x : OddRC 1 k (n - k * k) => x.1.parts.count 1) heq
            dsimp [F, castOddRC] at hc
            omega
          | inr p2 =>
            have h1 := hg_inj (castOddRC_inj heq_sum heq)
            exact congrArg Sum.inr (hf2_inj (Subtype.ext (congrArg (fun x : OddRC 1 0 _ => x.1) h1)))
      have hcard := Nat.card_le_card_of_injective F hFinj
      rw [Nat.card_sum] at hcard
      exact hcard
    · have h0 : oddRC (2 * (k + 1) + 1) (k + 1) (n + (k + 1) * (k + 1)) = 0 := by
        rw [← cardA_eq (by omega)]
        exact cardA_zero_of_gt (by omega) (by omega)
      rw [h0, add_zero]
      obtain ⟨f1, hf1_inj, _⟩ := subConst_injective_on_oddRC hk hkn
      exact Nat.card_le_card_of_injective f1 hf1_inj
  · have h1 : cardA n k = 0 := cardA_zero_of_gt hk (by omega)
    have h2 : cardA n (k + 1) = 0 := cardA_zero_of_gt (by omega) (by nlinarith)
    omega

private lemma cardB_three_pack {n : ℕ} (hn : 21 ≤ n) :
    cardA n 3 + cardA n 4 + oddCount (n - 21) ≤ cardB n 3 := by
  classical
  rw [cardB_eq (by omega), if_pos (by omega), cardA_eq (by omega), cardA_eq (by omega)]
  obtain ⟨f1, hf1_inj, hf1_cnt⟩ := subConst_injective_on_oddRC (n := n) (k := 3) (by omega) (by omega)
  obtain ⟨f2, hf2_inj, hf2_cnt⟩ := subConst_injective_on_oddRC (n := n) (k := 4) (by omega) (by omega)
  obtain ⟨g2, hg2_inj, hg2_cnt⟩ := addOnes_inj 7 3 (n - 16) (by omega)
  obtain ⟨g3, hg3_inj, hg3_cnt⟩ := addOnes_inj 12 3 (n - 21) (by omega)
  have heq2 : n - 16 + 7 = n - 3 * 3 := by omega
  have heq3 : n - 21 + 12 = n - 3 * 3 := by omega
  let F : (OddRC 7 3 (n + 9) ⊕ OddRC 9 4 (n + 16)) ⊕ OddRC 1 0 (n - 21) → OddRC 1 3 (n - 9) := fun s =>
    match s with
    | Sum.inl (Sum.inl p) => f1 p
    | Sum.inl (Sum.inr p) => castOddRC heq2 (g2 ⟨(f2 p).1, (f2 p).2.1, Nat.zero_le _⟩)
    | Sum.inr p => castOddRC heq3 (g3 p)
  have hFinj : Function.Injective F := by
    intro s1 s2 heq
    have hcnt := congrArg (fun x : OddRC 1 3 (n - 9) => x.1.parts.count 1) heq
    rcases s1 with (p1 | p1) | p1 <;> rcases s2 with (p2 | p2) | p2
    · exact congrArg (Sum.inl ∘ Sum.inl) (hf1_inj heq)
    · have := hf1_cnt p1; have := hg2_cnt ⟨(f2 p2).1, (f2 p2).2.1, Nat.zero_le _⟩
      dsimp [F, castOddRC] at hcnt; omega
    · have := hf1_cnt p1; have := hg3_cnt p2; dsimp [F, castOddRC] at hcnt; omega
    · have := hf1_cnt p2; have := hg2_cnt ⟨(f2 p1).1, (f2 p1).2.1, Nat.zero_le _⟩
      dsimp [F, castOddRC] at hcnt; omega
    · exact congrArg (Sum.inl ∘ Sum.inr)
        (hf2_inj (Subtype.ext (congrArg (fun x : OddRC 1 0 _ => x.1) (hg2_inj (castOddRC_inj heq2 heq)))))
    · have h2a := hf2_cnt p1; have h2b := hg2_cnt ⟨(f2 p1).1, (f2 p1).2.1, Nat.zero_le _⟩
      have h3 := hg3_cnt p2; dsimp [F, castOddRC] at hcnt h2b; omega
    · have := hf1_cnt p2; have := hg3_cnt p1; dsimp [F, castOddRC] at hcnt; omega
    · have h2a := hf2_cnt p2; have h2b := hg2_cnt ⟨(f2 p2).1, (f2 p2).2.1, Nat.zero_le _⟩
      have h3 := hg3_cnt p1; dsimp [F, castOddRC] at hcnt h2b; omega
    · exact congrArg Sum.inr (hg3_inj (castOddRC_inj heq3 heq))
  have hcard := Nat.card_le_card_of_injective F hFinj
  rw [Nat.card_sum, Nat.card_sum] at hcard
  exact hcard

private lemma sum_Icc_insert_left {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have h1 : Finset.Icc a b = {a} ∪ Finset.Icc (a + 1) b := by ext x; simp; omega
  have hdisj : Disjoint ({a} : Finset ℕ) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢; omega
  rw [h1, Finset.sum_union hdisj, Finset.sum_singleton]

private lemma sum_Icc_insert_right {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = ∑ k ∈ Finset.Icc a b, f k + f (b + 1) := by
  have h1 : Finset.Icc a (b + 1) = Finset.Icc a b ∪ {b + 1} := by ext x; simp; omega
  have hdisj : Disjoint (Finset.Icc a b) ({b + 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢; omega
  rw [h1, Finset.sum_union hdisj, Finset.sum_singleton]

private lemma sum_cardB_ge_three {n : ℕ} (hn : 21 ≤ n) :
    cardA n 3 + 2 * (∑ k ∈ Finset.Icc 4 n, cardA n k) + oddCount (n - 21) ≤
      ∑ k ∈ Finset.Icc 3 n, cardB n k := by
  have hsplit := sum_Icc_insert_left (a := 3) (b := n) (by omega) (cardB n)
  have h4 : ∑ k ∈ Finset.Icc 4 n, (cardA n k + cardA n (k + 1)) ≤ ∑ k ∈ Finset.Icc 4 n, cardB n k :=
    Finset.sum_le_sum (fun k hk => cardA_shifted_pack (by simp at hk; omega))
  rw [Finset.sum_add_distrib] at h4
  have hbij : ∑ k ∈ Finset.Icc 4 n, cardA n (k + 1) = ∑ k ∈ Finset.Icc 5 (n + 1), cardA n k := by
    apply Finset.sum_bij (fun k _ => k + 1)
    · intro k hk; simp at hk ⊢; omega
    · intro a _ b _ h; omega
    · intro k hk; simp at hk; exact ⟨k - 1, by simp; omega, by omega⟩
    · intro _ _; rfl
  have hL := sum_Icc_insert_left (a := 4) (b := n + 1) (by omega) (cardA n)
  have hR := sum_Icc_insert_right (a := 4) (b := n) (by omega) (cardA n)
  have h3 := cardB_three_pack hn
  rw [show 3 + 1 = 4 from rfl] at hsplit
  rw [show 4 + 1 = 5 from rfl] at hL
  omega

private lemma reduction_ge_21 {n : ℕ} (hn : 21 ≤ n)
    (hineq : oddR 3 n + 2 * oddR 3 (n + 1) + 2 * oddR 5 (n + 4) + oddR 7 (n + 9) + 1 <
      oddCount (n - 4) + oddCount (n - 21)) :
    2 * countPar n 0 < countPar n 1 := by
  rw [countPar_zero_eq, countPar_one_eq]
  have hA_split : ∑ k ∈ Finset.Icc 1 n, cardA n k =
      cardA n 1 + cardA n 2 + cardA n 3 + ∑ k ∈ Finset.Icc 4 n, cardA n k := by
    have h1 : Finset.Icc 1 n = {1, 2, 3} ∪ Finset.Icc 4 n := by ext x; simp; omega
    have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 n) := by
      rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢; omega
    rw [h1, Finset.sum_union hdisj]
    simp [add_assoc]
  have hB_split : ∑ k ∈ Finset.Icc 1 n, cardB n k =
      cardB n 1 + cardB n 2 + ∑ k ∈ Finset.Icc 3 n, cardB n k := by
    have h1 : Finset.Icc 1 n = {1, 2} ∪ Finset.Icc 3 n := by ext x; simp; omega
    have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 n) := by
      rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢; omega
    rw [h1, Finset.sum_union hdisj]
    simp [add_assoc]
  have hB1 : cardB n 1 = oddCount (n - 1) := cardB_one (by omega)
  have hB2 : oddCount (n - 4) ≤ cardB n 2 + 1 := cardB_two_ge (by omega)
  have hA1 : cardA n 1 = oddR 3 (n + 1) := cardA_one (by omega)
  have hA2 : cardA n 2 ≤ oddR 5 (n + 4) := by
    rw [cardA_eq (by omega)]; exact oddRC_le_oddR 5 2 (n + 4)
  have hA3 : cardA n 3 ≤ oddR 7 (n + 9) := by
    rw [cardA_eq (by omega)]; exact oddRC_le_oddR 7 3 (n + 9)
  have hOdd : oddCount n = oddCount (n - 1) + oddR 3 n := oddR_step_ge (r := 1) (by decide) (by omega)
  have hB3 := sum_cardB_ge_three hn
  rw [hA_split, hB_split]
  omega

-- Part 4: Convolution identity and finite push certificate for all n >= 67

private def Qlist : List ℤ :=
  [-1, 1, 0, 1, -1, -1, 1, 0, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def Qval (j : ℕ) : ℤ := Qlist.getD j 0

private def cumSumAux (r : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => f j
  | fuel + 1, j => if j < r then f j else f j + cumSumAux r f fuel (j - r)

private def cumSum (r : ℕ) (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  cumSumAux r f j j

private lemma cumSumAux_eq_of_le {r : ℕ} (hr : 0 < r) (f : ℕ → ℤ) :
    ∀ fuel1 fuel2 j, j ≤ fuel1 → j ≤ fuel2 → cumSumAux r f fuel1 j = cumSumAux r f fuel2 j := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 j hj1 _
    have hj0 : j = 0 := by omega
    subst hj0
    cases fuel2 with
    | zero => rfl
    | succ f2 => simp [cumSumAux, hr]
  | succ f1 ih =>
    intro fuel2 j hj1 hj2
    cases fuel2 with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      simp [cumSumAux, hr]
    | succ f2 =>
      simp only [cumSumAux]
      split
      · rfl
      · congr 1
        exact ih f2 (j - r) (by omega) (by omega)

private lemma cumSum_lt {r : ℕ} (_hr : 0 < r) (f : ℕ → ℤ) {j : ℕ} (hj : j < r) :
    cumSum r f j = f j := by
  cases j with
  | zero => rfl
  | succ k => simp [cumSum, cumSumAux, hj]

private lemma cumSum_ge {r : ℕ} (hr : 0 < r) (f : ℕ → ℤ) {j : ℕ} (hj : r ≤ j) :
    cumSum r f j = f j + cumSum r f (j - r) := by
  cases j with
  | zero => omega
  | succ k =>
    simp only [cumSum, cumSumAux, show ¬ (k + 1 < r) by omega, ↓reduceIte]
    congr 1
    exact cumSumAux_eq_of_le hr f k (k + 1 - r) (k + 1 - r) (by omega) le_rfl

private def cumSumRev (r : ℕ) (f : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | m + 1 =>
    let cur := cumSumRev r f m
    (if m < r then f m else f m + cur.getD (r - 1) 0) :: cur

private lemma cumSumRev_getD_lt (r : ℕ) (f : ℕ → ℤ) :
    ∀ k j, j < k → (cumSumRev r f k).getD (k - 1 - j) 0 = (cumSumRev r f (j + 1)).getD 0 0 := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk; simp
    · have hlt : j < k := by omega
      have hsub : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hsub, cumSumRev, List.getD_cons_succ]
      exact ih j hlt

private lemma cumSumRev_eq {r : ℕ} (hr : 0 < r) (f : ℕ → ℤ) :
    ∀ k j, j < k → (cumSumRev r f k).getD (k - 1 - j) 0 = cumSum r f j := by
  intro k j hj
  rw [cumSumRev_getD_lt r f k j hj]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    simp only [cumSumRev, List.getD_cons_zero]
    by_cases hjr : j < r
    · simp only [hjr, ↓reduceIte, cumSum_lt hr f hjr]
    · simp only [hjr, ↓reduceIte]
      rw [cumSum_ge hr f (by omega)]
      congr 1
      have hidx : r - 1 = j - 1 - (j - r) := by omega
      have hlt : j - r < j := by omega
      rw [hidx, cumSumRev_getD_lt r f j (j - r) hlt]
      exact ih (j - r) hlt (by omega)

private lemma conv_step {r : ℕ} (hr : r % 2 = 1) (f : ℕ → ℤ) :
    ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), f j * (oddR r (m - j) : ℤ) =
        ∑ j ∈ Finset.range (m + 1), cumSum r f j * (oddR (r + 2) (m - j) : ℤ) := by
  have hrpos : 0 < r := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have h1 : ∑ j ∈ Finset.range (m + 1), f j * (oddR r (m - j) : ℤ) =
        (∑ j ∈ Finset.range (m + 1), f j * (oddR (r + 2) (m - j) : ℤ)) +
        (∑ j ∈ Finset.range (m + 1), if r ≤ m - j then f j * (oddR r (m - j - r) : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hle : r ≤ m - j
      · simp only [hle, ↓reduceIte]
        rw [oddR_step_ge hr hle, Nat.cast_add]; ring
      · simp only [hle, ↓reduceIte, add_zero]
        rw [oddR_step_lt hr (by omega)]
    rw [h1]
    by_cases hmr : r ≤ m
    · have h2 : (∑ j ∈ Finset.range (m + 1), if r ≤ m - j then f j * (oddR r (m - j - r) : ℤ) else 0) =
          ∑ j ∈ Finset.range (m - r + 1), f j * (oddR r ((m - r) - j) : ℤ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext j; simp; omega
        · intro j hj; simp at hj
          rw [show m - j - r = m - r - j by omega]
      rw [h2, ih (m - r) (by omega)]
      have h3 : (∑ j ∈ Finset.range (m - r + 1), cumSum r f j * (oddR (r + 2) ((m - r) - j) : ℤ)) =
          ∑ j ∈ Finset.range (m + 1), if r ≤ j then cumSum r f (j - r) * (oddR (r + 2) (m - j) : ℤ) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_bij (fun j _ => j + r)
        · intro j hj; simp at hj ⊢; omega
        · intro a _ b _ h; omega
        · intro j hj; simp at hj; exact ⟨j - r, by simp; omega, by omega⟩
        · intro j hj; simp at hj
          rw [show j + r - r = j by omega, show m - (j + r) = m - r - j by omega]
      rw [h3, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : r ≤ j
      · simp only [hj, ↓reduceIte]
        rw [cumSum_ge hrpos f hj]; ring
      · simp only [hj, ↓reduceIte, add_zero]
        rw [cumSum_lt hrpos f (by omega)]
    · have h2 : (∑ j ∈ Finset.range (m + 1), if r ≤ m - j then f j * (oddR r (m - j - r) : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj; simp at hj; simp [show ¬ (r ≤ m - j) by omega]
      rw [h2, add_zero]
      apply Finset.sum_congr rfl
      intro j hj; simp at hj; rw [cumSum_lt hrpos f (by omega)]

private def P1 (j : ℕ) : ℤ := cumSum 1 Qval j
private def P2 (j : ℕ) : ℤ := cumSum 3 P1 j
private def P3 (j : ℕ) : ℤ := cumSum 5 P2 j
private def P4 (j : ℕ) : ℤ := cumSum 7 P3 j
private def P5 (j : ℕ) : ℤ := cumSum 9 P4 j

private def P1rev : List ℤ := cumSumRev 1 Qval 77
private def P2rev : List ℤ := cumSumRev 3 (fun j => P1rev.getD (76 - j) 0) 77
private def P3rev : List ℤ := cumSumRev 5 (fun j => P2rev.getD (76 - j) 0) 77
private def P4rev : List ℤ := cumSumRev 7 (fun j => P3rev.getD (76 - j) 0) 77
private def P5rev : List ℤ := cumSumRev 9 (fun j => P4rev.getD (76 - j) 0) 77

private lemma cumSum_congr {r : ℕ} (hr : 0 < r) {f g : ℕ → ℤ} {k : ℕ}
    (h : ∀ j < k, f j = g j) : ∀ j < k, cumSum r f j = cumSum r g j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hjr : j < r
    · rw [cumSum_lt hr f hjr, cumSum_lt hr g hjr, h j hj]
    · rw [cumSum_ge hr f (by omega), cumSum_ge hr g (by omega), h j hj, ih (j - r) (by omega) (by omega)]

private lemma P1rev_eq {j : ℕ} (hj : j < 77) : P1rev.getD (76 - j) 0 = P1 j :=
  cumSumRev_eq (by omega) Qval 77 j hj

private lemma P2rev_eq {j : ℕ} (hj : j < 77) : P2rev.getD (76 - j) 0 = P2 j := by
  rw [P2rev, cumSumRev_eq (by omega) _ 77 j hj]
  exact cumSum_congr (by omega) (fun i hi => P1rev_eq hi) j hj

private lemma P3rev_eq {j : ℕ} (hj : j < 77) : P3rev.getD (76 - j) 0 = P3 j := by
  rw [P3rev, cumSumRev_eq (by omega) _ 77 j hj]
  exact cumSum_congr (by omega) (fun i hi => P2rev_eq hi) j hj

private lemma P4rev_eq {j : ℕ} (hj : j < 77) : P4rev.getD (76 - j) 0 = P4 j := by
  rw [P4rev, cumSumRev_eq (by omega) _ 77 j hj]
  exact cumSum_congr (by omega) (fun i hi => P3rev_eq hi) j hj

private lemma P5rev_eq {j : ℕ} (hj : j < 77) : P5rev.getD (76 - j) 0 = P5 j := by
  rw [P5rev, cumSumRev_eq (by omega) _ 77 j hj]
  exact cumSum_congr (by omega) (fun i hi => P4rev_eq hi) j hj

private def P5vals : List ℤ := [1633, 1530, 1434, 1352, 1264, 1180, 1110, 1034, 961, 903, 837, 775, 724, 668, 616, 575, 527, 482, 450, 409, 372, 345, 311, 281, 260, 233, 207, 191, 170, 149, 137, 119, 103, 95, 80, 69, 63, 52, 43, 39, 31, 23, 23, 16, 11, 12, 7, 3, 3, 1, -2, 0, -3, -4, -2, -4, -4, -4, -4, -5, -2, -4, -5, -1, -3, -2, -2, -2, -2, -1, 0, -2, 0, 0, 0, 0, -1]

private lemma P5rev_eq_vals : ∀ j < 77, P5vals.getD (76 - j) 0 = P5 j := by
  have h1 : ∀ j < 77, P5vals.getD (76 - j) 0 = P5rev.getD (76 - j) 0 := by decide
  intro j hj
  rw [h1 j hj, P5rev_eq hj]

private lemma P1_eq_two {j : ℕ} (hj : 30 ≤ j) : P1 j = 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero =>
    rw [← P1rev_eq (by omega)]
    decide
  | succ d ih =>
    rw [show 30 + (d + 1) = (30 + d) + 1 from by omega]
    rw [P1, cumSum_ge (by omega) Qval (by omega)]
    have hq0 : Qval (30 + d + 1) = 0 := by
      simp only [Qval, Qlist]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp)]
      rfl
    rw [hq0, zero_add, show 30 + d + 1 - 1 = 30 + d from by omega]
    exact ih (by omega)

private lemma P1_nonneg {j : ℕ} (hj : 10 ≤ j) : 0 ≤ P1 j := by
  by_cases h30 : j < 30
  · rw [← P1rev_eq (by omega)]
    have hcheck : ∀ i < 30, 10 ≤ i → 0 ≤ P1rev.getD (76 - i) 0 := by decide
    exact hcheck j h30 hj
  · rw [P1_eq_two (by omega)]; norm_num

private lemma P2_nonneg : ∀ j, 15 ≤ j → 0 ≤ P2 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases h18 : j < 18
    · rw [← P2rev_eq (by omega)]
      have hcheck : ∀ i < 18, 15 ≤ i → 0 ≤ P2rev.getD (76 - i) 0 := by decide
      exact hcheck j h18 hj
    · rw [P2, cumSum_ge (by omega) P1 (by omega)]
      have h1 := P1_nonneg (j := j) (by omega)
      have h2 : 0 ≤ cumSum 3 P1 (j - 3) := ih (j - 3) (by omega) (by omega)
      linarith

private lemma P3_nonneg : ∀ j, 21 ≤ j → 0 ≤ P3 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases h26 : j < 26
    · rw [← P3rev_eq (by omega)]
      have hcheck : ∀ i < 26, 21 ≤ i → 0 ≤ P3rev.getD (76 - i) 0 := by decide
      exact hcheck j h26 hj
    · rw [P3, cumSum_ge (by omega) P2 (by omega)]
      have h1 := P2_nonneg j (by omega)
      have h2 : 0 ≤ cumSum 5 P2 (j - 5) := ih (j - 5) (by omega) (by omega)
      linarith

private lemma P4_nonneg : ∀ j, 23 ≤ j → 0 ≤ P4 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases h30 : j < 30
    · rw [← P4rev_eq (by omega)]
      have hcheck : ∀ i < 30, 23 ≤ i → 0 ≤ P4rev.getD (76 - i) 0 := by decide
      exact hcheck j h30 hj
    · rw [P4, cumSum_ge (by omega) P3 (by omega)]
      have h1 := P3_nonneg j (by omega)
      have h2 : 0 ≤ cumSum 7 P3 (j - 7) := ih (j - 7) (by omega) (by omega)
      linarith

private lemma P5_ge_two : ∀ j, 36 ≤ j → 2 ≤ P5 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases h45 : j < 45
    · rw [← P5rev_eq (by omega)]
      have hcheck : ∀ i < 45, 36 ≤ i → 2 ≤ P5rev.getD (76 - i) 0 := by decide
      exact hcheck j h45 hj
    · rw [P5, cumSum_ge (by omega) P4 (by omega)]
      have h1 := P4_nonneg j (by omega)
      have h2 : 2 ≤ cumSum 9 P4 (j - 9) := ih (j - 9) (by omega) (by omega)
      linarith

private def Dlist : List ℤ :=
  [1, 0, 1, 0, 1, 2, 1, 3, 3, 5, 5, 8, 8, 10, 13, 15, 17, 21, 24, 28, 33, 37, 43, 49, 56, 62, 73, 78,
   91, 99, 112, 120, 138, 147, 164, 180, 195, 214, 230, 253, 266, 296, 306, 339, 350, 384, 393, 430,
   437, 469, 483, 502, 519, 527, 547, 532, 559, 516, 539, 471, 481, 379, 367, 230, 170, 2]

private def Dval (j : ℕ) : ℤ := Dlist.getD j 0

private lemma Dval_zero_of_ge {j : ℕ} (hj : 66 ≤ j) : Dval j = 0 := by
  simp only [Dval, Dlist]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
  rfl

private lemma Dval_nonneg (j : ℕ) : 0 ≤ Dval j := by
  by_cases h : j < 66
  · have hcheck : ∀ i < 66, 0 ≤ Dval i := by decide
    exact hcheck j h
  · rw [Dval_zero_of_ge (by omega)]

private def Cval (j : ℕ) : ℤ :=
  P5 j + Dval j - (if 2 ≤ j then Dval (j - 2) else 0) - (if 11 ≤ j then Dval (j - 11) else 0)

private def CvalFast (j : ℕ) : ℤ :=
  P5rev.getD (76 - j) 0 + Dval j - (if 2 ≤ j then Dval (j - 2) else 0) - (if 11 ≤ j then Dval (j - 11) else 0)

private lemma CvalFast_eq {j : ℕ} (hj : j < 77) : CvalFast j = Cval j := by
  simp only [CvalFast, Cval, P5rev_eq hj]

private lemma Cval_nonneg (j : ℕ) : 0 ≤ Cval j := by
  by_cases h : j < 77
  · rw [← CvalFast_eq h]
    have hcheck : ∀ i < 77, 0 ≤ CvalFast i := by decide
    exact hcheck j h
  · simp only [Cval, Dval_zero_of_ge (by omega : 66 ≤ j),
      show 2 ≤ j by omega, ↓reduceIte, Dval_zero_of_ge (by omega : 66 ≤ j - 2),
      show 11 ≤ j by omega, Dval_zero_of_ge (by omega : 66 ≤ j - 11)]
    have := P5_ge_two j (by omega)
    omega

private lemma Cval_ge_two {j : ℕ} (hj : 76 ≤ j) : 2 ≤ Cval j := by
  by_cases h76 : j = 76
  · subst h76
    have hp76 : 4 ≤ P5 76 := by rw [← P5rev_eq_vals 76 (by omega)]; decide
    have hd76 : Dval 76 = 0 := Dval_zero_of_ge (by omega)
    have hd74 : Dval 74 = 0 := Dval_zero_of_ge (by omega)
    have hd65 : Dval 65 = 2 := by decide
    simp only [Cval, hd76, hd74, hd65]
    omega
  · simp only [Cval, Dval_zero_of_ge (by omega : 66 ≤ j),
      show 2 ≤ j by omega, ↓reduceIte, Dval_zero_of_ge (by omega : 66 ≤ j - 2),
      show 11 ≤ j by omega, Dval_zero_of_ge (by omega : 66 ≤ j - 11)]
    have := P5_ge_two j (by omega)
    omega

private lemma push_ineq {m : ℕ} (hm : 76 ≤ m) :
    2 ≤ ∑ j ∈ Finset.range (m + 1), P5 j * (oddR 11 (m - j) : ℤ) := by
  have hdiff : ∑ j ∈ Finset.range (m + 1), P5 j * (oddR 11 (m - j) : ℤ) -
      ∑ j ∈ Finset.range (m + 1), Cval j * (oddR 11 (m - j) : ℤ) =
      ∑ j ∈ Finset.range 66,
        Dval j * ((oddR 11 (m - j - 2) : ℤ) + (oddR 11 (m - j - 11) : ℤ) - (oddR 11 (m - j) : ℤ)) := by
    have hsplit : ∑ j ∈ Finset.range (m + 1), Cval j * (oddR 11 (m - j) : ℤ) =
        (∑ j ∈ Finset.range (m + 1), P5 j * (oddR 11 (m - j) : ℤ)) +
        (∑ j ∈ Finset.range (m + 1), Dval j * (oddR 11 (m - j) : ℤ)) -
        (∑ j ∈ Finset.range (m + 1), (if 2 ≤ j then Dval (j - 2) else 0) * (oddR 11 (m - j) : ℤ)) -
        (∑ j ∈ Finset.range (m + 1), (if 11 ≤ j then Dval (j - 11) else 0) * (oddR 11 (m - j) : ℤ)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _; simp only [Cval]; ring
    have hD0 : ∑ j ∈ Finset.range (m + 1), Dval j * (oddR 11 (m - j) : ℤ) =
        ∑ j ∈ Finset.range 66, Dval j * (oddR 11 (m - j) : ℤ) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : 66 ≤ m + 1))]
      intro j _ hj; simp at hj; rw [Dval_zero_of_ge (by omega), zero_mul]
    have hD2 : ∑ j ∈ Finset.range (m + 1), (if 2 ≤ j then Dval (j - 2) else 0) * (oddR 11 (m - j) : ℤ) =
        ∑ j ∈ Finset.range 66, Dval j * (oddR 11 (m - j - 2) : ℤ) := by
      rw [← Finset.sum_filter_of_ne (p := fun j => 2 ≤ j ∧ j < 68)]
      · apply Finset.sum_bij (fun j _ => j - 2)
        · intro j hj; simp at hj ⊢; omega
        · intro a ha b hb h; simp at ha hb; omega
        · intro j hj; simp at hj; exact ⟨j + 2, by simp; omega, by omega⟩
        · intro j hj; simp at hj; simp only [hj.2.1, ↓reduceIte]
          rw [show m - j = m - (j - 2) - 2 by omega]
      · intro j hj hne
        simp at hj ⊢
        by_cases h2 : 2 ≤ j
        · refine ⟨h2, ?_⟩
          by_contra hge
          apply hne
          simp only [h2, ↓reduceIte, Dval_zero_of_ge (by omega : 66 ≤ j - 2), zero_mul]
        · exfalso; apply hne; simp [h2]
    have hD11 : ∑ j ∈ Finset.range (m + 1), (if 11 ≤ j then Dval (j - 11) else 0) * (oddR 11 (m - j) : ℤ) =
        ∑ j ∈ Finset.range 66, Dval j * (oddR 11 (m - j - 11) : ℤ) := by
      rw [← Finset.sum_filter_of_ne (p := fun j => 11 ≤ j ∧ j < 77)]
      · apply Finset.sum_bij (fun j _ => j - 11)
        · intro j hj; simp at hj ⊢; omega
        · intro a ha b hb h; simp at ha hb; omega
        · intro j hj; simp at hj; exact ⟨j + 11, by simp; omega, by omega⟩
        · intro j hj; simp at hj; simp only [hj.2.1, ↓reduceIte]
          rw [show m - j = m - (j - 11) - 11 by omega]
      · intro j hj hne
        simp at hj ⊢
        by_cases h11 : 11 ≤ j
        · refine ⟨h11, ?_⟩
          by_contra hge
          apply hne
          simp only [h11, ↓reduceIte, Dval_zero_of_ge (by omega : 66 ≤ j - 11), zero_mul]
        · exfalso; apply hne; simp [h11]
    rw [hsplit, hD0, hD2, hD11]
    have : ∀ (a b c d : ℤ), a - (a + b - c - d) = c + d - b := fun a b c d => by ring
    rw [this, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _; ring
  have hpush_nonneg : 0 ≤ ∑ j ∈ Finset.range 66,
      Dval j * ((oddR 11 (m - j - 2) : ℤ) + (oddR 11 (m - j - 11) : ℤ) - (oddR 11 (m - j) : ℤ)) := by
    apply Finset.sum_nonneg
    intro j hj; simp at hj
    have hd := Dval_nonneg j
    have hle := oddR_le_shift2 (r := 11) (n := m - j) (by decide) (by omega)
    have hleZ : (oddR 11 (m - j) : ℤ) ≤ (oddR 11 (m - j - 2) : ℤ) + (oddR 11 (m - j - 11) : ℤ) := by
      exact_mod_cast hle
    exact mul_nonneg hd (by linarith)
  have hCsum : 2 ≤ ∑ j ∈ Finset.range (m + 1), Cval j * (oddR 11 (m - j) : ℤ) := by
    have hmem : m ∈ Finset.range (m + 1) := by simp
    have hterm : Cval m * (oddR 11 (m - m) : ℤ) ≤ ∑ j ∈ Finset.range (m + 1), Cval j * (oddR 11 (m - j) : ℤ) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (Cval_nonneg j) (Nat.cast_nonneg _)) hmem
    have h0 : oddR 11 (m - m) = 1 := by simp [oddR, oddRC_zero]
    have hc2 := Cval_ge_two hm
    rw [h0, Nat.cast_one, mul_one] at hterm
    linarith
  linarith

private lemma oddR_sub_eq {r k : ℕ} (hr : r % 2 = 1) (hk : r ≤ k) :
    (oddR (r + 2) k : ℤ) = (oddR r k : ℤ) - (oddR r (k - r) : ℤ) := by
  have h := oddR_step_ge hr hk
  omega

private lemma Qsum_eq_diff {n : ℕ} (hn : 21 ≤ n) :
    ∑ j ∈ Finset.range (n + 9 + 1), Qval j * (oddR 1 (n + 9 - j) : ℤ) =
      (oddCount (n - 4) : ℤ) + (oddCount (n - 21) : ℤ) -
        ((oddR 3 n : ℤ) + 2 * (oddR 3 (n + 1) : ℤ) + 2 * (oddR 5 (n + 4) : ℤ) + (oddR 7 (n + 9) : ℤ)) := by
  have hsub : ∑ j ∈ Finset.range (n + 9 + 1), Qval j * (oddR 1 (n + 9 - j) : ℤ) =
      ∑ j ∈ Finset.range 31, Qval j * (oddR 1 (n + 9 - j) : ℤ) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 31 ≤ n + 9 + 1))]
    intro j _ hj; simp at hj
    have hq0 : Qval j = 0 := by
      simp only [Qval, Qlist]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [hq0, zero_mul]
  rw [hsub]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Qval, Qlist,
    List.getD_cons_zero, List.getD_cons_succ]
  have h3_n : (oddR 3 n : ℤ) = (oddR 1 n : ℤ) - (oddR 1 (n - 1) : ℤ) :=
    oddR_sub_eq (r := 1) (by decide) (by omega)
  have h3_n1 : (oddR 3 (n + 1) : ℤ) = (oddR 1 (n + 1) : ℤ) - (oddR 1 n : ℤ) := by
    simpa [show n + 1 - 1 = n by omega] using oddR_sub_eq (r := 1) (k := n + 1) (by decide) (by omega)
  have h5_n4 : (oddR 5 (n + 4) : ℤ) = (oddR 3 (n + 4) : ℤ) - (oddR 3 (n + 1) : ℤ) := by
    simpa [show n + 4 - 3 = n + 1 by omega] using oddR_sub_eq (r := 3) (k := n + 4) (by decide) (by omega)
  have h3_n4 : (oddR 3 (n + 4) : ℤ) = (oddR 1 (n + 4) : ℤ) - (oddR 1 (n + 3) : ℤ) := by
    simpa [show n + 4 - 1 = n + 3 by omega] using oddR_sub_eq (r := 1) (k := n + 4) (by decide) (by omega)
  have h7_n9 : (oddR 7 (n + 9) : ℤ) = (oddR 5 (n + 9) : ℤ) - (oddR 5 (n + 4) : ℤ) := by
    simpa [show n + 9 - 5 = n + 4 by omega] using oddR_sub_eq (r := 5) (k := n + 9) (by decide) (by omega)
  have h5_n9 : (oddR 5 (n + 9) : ℤ) = (oddR 3 (n + 9) : ℤ) - (oddR 3 (n + 6) : ℤ) := by
    simpa [show n + 9 - 3 = n + 6 by omega] using oddR_sub_eq (r := 3) (k := n + 9) (by decide) (by omega)
  have h3_n9 : (oddR 3 (n + 9) : ℤ) = (oddR 1 (n + 9) : ℤ) - (oddR 1 (n + 8) : ℤ) := by
    simpa [show n + 9 - 1 = n + 8 by omega] using oddR_sub_eq (r := 1) (k := n + 9) (by decide) (by omega)
  have h3_n6 : (oddR 3 (n + 6) : ℤ) = (oddR 1 (n + 6) : ℤ) - (oddR 1 (n + 5) : ℤ) := by
    simpa [show n + 6 - 1 = n + 5 by omega] using oddR_sub_eq (r := 1) (k := n + 6) (by decide) (by omega)
  rw [h7_n9, h5_n9, h5_n4, h3_n9, h3_n6, h3_n4, h3_n1, h3_n]
  simp only [oddCount,
    show n + 9 - 0 = n + 9 from by omega,
    show n + 9 - 1 = n + 8 from by omega,
    show n + 9 - 3 = n + 6 from by omega,
    show n + 9 - 4 = n + 5 from by omega,
    show n + 9 - 5 = n + 4 from by omega,
    show n + 9 - 6 = n + 3 from by omega,
    show n + 9 - 8 = n + 1 from by omega,
    show n + 9 - 10 = n - 1 from by omega,
    show n + 9 - 13 = n - 4 from by omega,
    show n + 9 - 30 = n - 21 from by omega]
  ring

private lemma solve_ge_67 {n : ℕ} (hn : 67 ≤ n) : 2 * countPar n 0 < countPar n 1 := by
  apply reduction_ge_21 (by omega)
  have hconv : ∑ j ∈ Finset.range (n + 9 + 1), Qval j * (oddR 1 (n + 9 - j) : ℤ) =
      ∑ j ∈ Finset.range (n + 9 + 1), P5 j * (oddR 11 (n + 9 - j) : ℤ) := by
    rw [conv_step (r := 1) (by decide) Qval (n + 9)]
    change ∑ j ∈ Finset.range (n + 9 + 1), P1 j * (oddR 3 (n + 9 - j) : ℤ) = _
    rw [conv_step (r := 3) (by decide) P1 (n + 9)]
    change ∑ j ∈ Finset.range (n + 9 + 1), P2 j * (oddR 5 (n + 9 - j) : ℤ) = _
    rw [conv_step (r := 5) (by decide) P2 (n + 9)]
    change ∑ j ∈ Finset.range (n + 9 + 1), P3 j * (oddR 7 (n + 9 - j) : ℤ) = _
    rw [conv_step (r := 7) (by decide) P3 (n + 9)]
    change ∑ j ∈ Finset.range (n + 9 + 1), P4 j * (oddR 9 (n + 9 - j) : ℤ) = _
    rw [conv_step (r := 9) (by decide) P4 (n + 9)]
    rfl
  have h2 := push_ineq (m := n + 9) (by omega)
  rw [← hconv, Qsum_eq_diff (by omega)] at h2
  omega

-- Part 5a: 1D reversed-List DP for oddR 11 m (m < 76) solving 33 <= n <= 66

private def oddR11Rev (r : ℕ) (prevRev : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
    let cur := oddR11Rev r prevRev m
    let pv := prevRev.getD (75 - m) 0
    (if m < r then pv else pv + cur.getD (r - 1) 0) :: cur

private lemma oddR11Rev_getD_lt (r : ℕ) (prevRev : List ℕ) :
    ∀ k m, m < k → (oddR11Rev r prevRev k).getD (k - 1 - m) 0 = (oddR11Rev r prevRev (m + 1)).getD 0 0 := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    by_cases hmk : m = k
    · subst hmk; simp
    · have hlt : m < k := by omega
      have hsub : k + 1 - 1 - m = (k - 1 - m) + 1 := by omega
      rw [hsub, oddR11Rev, List.getD_cons_succ]
      exact ih m hlt

private lemma oddR11Rev_correct {r : ℕ} (hr : r % 2 = 1) (prevRev : List ℕ)
    (hprev : ∀ m < 76, prevRev.getD (75 - m) 0 = oddR (r + 2) m) :
    ∀ k ≤ 76, ∀ m < k, (oddR11Rev r prevRev k).getD (k - 1 - m) 0 = oddR r m := by
  intro k hk m hm
  rw [oddR11Rev_getD_lt r prevRev k m hm]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    simp only [oddR11Rev, List.getD_cons_zero]
    by_cases hmr : m < r
    · simp only [hmr, ↓reduceIte, hprev m (by omega), oddR_step_lt hr hmr]
    · simp only [hmr, ↓reduceIte, hprev m (by omega)]
      have hidx : r - 1 = m - 1 - (m - r) := by omega
      have hlt : m - r < m := by omega
      rw [hidx, oddR11Rev_getD_lt r prevRev m (m - r) hlt, ih (m - r) hlt (by omega),
          oddR_step_ge (n := m) hr (by omega)]
      omega

private def baseOddRRev : List ℕ := List.replicate 75 0 ++ [1]

private lemma baseOddRRev_getD {m : ℕ} (hm : m < 76) :
    baseOddRRev.getD (75 - m) 0 = if m = 0 then 1 else 0 := by
  have hcheck : ∀ i < 76, baseOddRRev.getD (75 - i) 0 = if i = 0 then 1 else 0 := by decide
  exact hcheck m hm

private def oddR11Chain : ℕ → List ℕ
  | 0 => baseOddRRev
  | s + 1 => oddR11Rev (77 - 2 * (s + 1)) (oddR11Chain s) 76

private lemma oddR11Chain_correct :
    ∀ s ≤ 33, ∀ m < 76, (oddR11Chain s).getD (75 - m) 0 = oddR (77 - 2 * s) m := by
  intro s
  induction s with
  | zero =>
    intro _ m hm
    rw [oddR11Chain, baseOddRRev_getD hm]
    by_cases hm0 : m = 0
    · subst hm0; simp [oddR, oddRC_zero]
    · simp only [hm0, ↓reduceIte, oddR]
      exact (oddRC_lt (by omega) (by omega)).symm
  | succ s ih =>
    intro hs m hm
    have hprev : ∀ m' < 76, (oddR11Chain s).getD (75 - m') 0 = oddR (77 - 2 * (s + 1) + 2) m' := by
      rw [show 77 - 2 * (s + 1) + 2 = 77 - 2 * s by omega]
      exact ih (by omega)
    exact oddR11Rev_correct (by omega) (oddR11Chain s) hprev 76 le_rfl m hm

private def oddR11List : List ℕ := oddR11Chain 33

private def oddR11vals : List ℕ := [79, 73, 68, 63, 59, 54, 51, 47, 44, 40, 38, 34, 33, 29, 28, 25, 24, 21, 21, 18, 18, 15, 15, 13, 13, 11, 11, 9, 9, 8, 8, 7, 6, 6, 5, 5, 4, 5, 3, 4, 2, 4, 2, 3, 1, 3, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private lemma oddR11List_eq_vals : oddR11List = oddR11vals := by decide

private lemma oddR11vals_eq {m : ℕ} (hm : m < 76) : oddR11vals.getD (75 - m) 0 = oddR 11 m := by
  rw [← oddR11List_eq_vals]
  exact oddR11Chain_correct 33 le_rfl m hm

private def p5ConvFast (m : ℕ) : ℤ :=
  (List.range (m + 1)).foldl
    (fun acc j => acc + P5vals.getD (76 - j) 0 * (oddR11vals.getD (75 - (m - j)) 0 : ℤ)) 0

private lemma foldl_add_range (f : ℕ → ℤ) :
    ∀ k (acc : ℤ), (List.range k).foldl (fun a j => a + f j) acc = acc + ∑ j ∈ Finset.range k, f j := by
  intro k
  induction k with
  | zero => intro acc; simp
  | succ k ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
    ring

private lemma p5ConvFast_eq {m : ℕ} (hm : m < 76) :
    p5ConvFast m = ∑ j ∈ Finset.range (m + 1), P5 j * (oddR 11 (m - j) : ℤ) := by
  rw [p5ConvFast, foldl_add_range, zero_add]
  apply Finset.sum_congr rfl
  intro j hj; simp at hj
  rw [P5rev_eq_vals j (by omega), oddR11vals_eq (by omega)]

private lemma p5ConvFast_ge_two : ∀ m < 76, 42 ≤ m → 2 ≤ p5ConvFast m := by decide

private lemma solve_33_66 {n : ℕ} (hn1 : 33 ≤ n) (hn2 : n ≤ 66) :
    2 * countPar n 0 < countPar n 1 := by
  apply reduction_ge_21 (by omega)
  have hconv : ∑ j ∈ Finset.range (n + 9 + 1), Qval j * (oddR 1 (n + 9 - j) : ℤ) =
      ∑ j ∈ Finset.range (n + 9 + 1), P5 j * (oddR 11 (n + 9 - j) : ℤ) := by
    rw [conv_step (r := 1) (by decide) Qval (n + 9)]
    change ∑ j ∈ Finset.range (n + 9 + 1), P1 j * (oddR 3 (n + 9 - j) : ℤ) = _
    rw [conv_step (r := 3) (by decide) P1 (n + 9)]
    change ∑ j ∈ Finset.range (n + 9 + 1), P2 j * (oddR 5 (n + 9 - j) : ℤ) = _
    rw [conv_step (r := 5) (by decide) P2 (n + 9)]
    change ∑ j ∈ Finset.range (n + 9 + 1), P3 j * (oddR 7 (n + 9 - j) : ℤ) = _
    rw [conv_step (r := 7) (by decide) P3 (n + 9)]
    change ∑ j ∈ Finset.range (n + 9 + 1), P4 j * (oddR 9 (n + 9 - j) : ℤ) = _
    rw [conv_step (r := 9) (by decide) P4 (n + 9)]
    rfl
  have h2 := p5ConvFast_ge_two (n + 9) (by omega) (by omega)
  rw [p5ConvFast_eq (by omega), ← hconv, Qsum_eq_diff (by omega)] at h2
  omega

-- Part 5b: Small exact reversed-List DP (m < 58, c < 6, 29 steps) for n = 23 and 25 <= n <= 32

private def stepRow6 (prev sub : List ℕ) : List ℕ :=
  match sub with
  | [] => prev
  | s0 :: _ => List.zipWith (· + ·) (s0 :: sub) prev

private lemma stepRow6_len {prev sub : List ℕ} (hp : prev.length = 6) (hs : sub.length = 6) :
    (stepRow6 prev sub).length = 6 := by
  cases sub with
  | nil => simp at hs
  | cons s0 rest => simp [stepRow6, hp, hs]

private lemma stepRow6_getD {prev sub : List ℕ} (hp : prev.length = 6) (hs : sub.length = 6)
    {c : ℕ} (hc : c < 6) :
    (stepRow6 prev sub).getD c 0 = sub.getD (c - 1) 0 + prev.getD c 0 := by
  cases sub with
  | nil => simp at hs
  | cons s0 rest =>
    simp only [stepRow6]
    have hlen : (List.zipWith (· + ·) (s0 :: s0 :: rest) prev).length = 6 := by simp [hp, hs]
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith]
    cases c with
    | zero =>
      simp only [Nat.zero_sub, List.getElem_cons_zero]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      rfl
    | succ c' =>
      simp only [Nat.add_sub_cancel, List.getElem_cons_succ]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

private def buildR6Rev (r : ℕ) (prevRev : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => []
  | m + 1 =>
    let cur := buildR6Rev r prevRev m
    let pRow := prevRev.getD (57 - m) []
    let row := if m < r then pRow else stepRow6 pRow (cur.getD (r - 1) [])
    row :: cur

private lemma buildR6Rev_getD_lt (r : ℕ) (prevRev : List (List ℕ)) :
    ∀ k m, m < k → (buildR6Rev r prevRev k).getD (k - 1 - m) [] = (buildR6Rev r prevRev (m + 1)).getD 0 [] := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    by_cases hmk : m = k
    · subst hmk; simp
    · have hlt : m < k := by omega
      have hsub : k + 1 - 1 - m = (k - 1 - m) + 1 := by omega
      rw [hsub, buildR6Rev, List.getD_cons_succ]
      exact ih m hlt

private lemma buildR6Rev_correct {r : ℕ} (hr : r % 2 = 1) (prevRev : List (List ℕ))
    (hprev : ∀ m < 58, (prevRev.getD (57 - m) []).length = 6 ∧
      ∀ c < 6, (prevRev.getD (57 - m) []).getD c 0 = oddRC (r + 2) c m) :
    ∀ k ≤ 58, ∀ m < k, ((buildR6Rev r prevRev k).getD (k - 1 - m) []).length = 6 ∧
      ∀ c < 6, ((buildR6Rev r prevRev k).getD (k - 1 - m) []).getD c 0 = oddRC r c m := by
  intro k hk m hm
  rw [buildR6Rev_getD_lt r prevRev k m hm]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    simp only [buildR6Rev, List.getD_cons_zero]
    by_cases hmr : m < r
    · simp only [hmr, ↓reduceIte]
      have ⟨hlen, hval⟩ := hprev m (by omega)
      refine ⟨hlen, fun c hc => ?_⟩
      rw [hval c hc]
      by_cases hm0 : m = 0
      · subst hm0; simp [oddRC_zero]
      · rw [oddRC_lt (by omega) hmr, oddRC_lt (by omega) (by omega)]
    · simp only [hmr, ↓reduceIte]
      have ⟨hlenP, hvalP⟩ := hprev m (by omega)
      have hidx : r - 1 = m - 1 - (m - r) := by omega
      have hlt : m - r < m := by omega
      have hsub_eq : (buildR6Rev r prevRev m).getD (r - 1) [] =
          (buildR6Rev r prevRev (m - r + 1)).getD 0 [] := by
        rw [hidx]; exact buildR6Rev_getD_lt r prevRev m (m - r) hlt
      have ⟨hlenS, hvalS⟩ := ih (m - r) hlt (by omega)
      rw [← hsub_eq] at hlenS hvalS
      refine ⟨stepRow6_len hlenP hlenS, fun c hc => ?_⟩
      rw [stepRow6_getD hlenP hlenS hc, hvalS (c - 1) (by omega), hvalP c hc, oddRC_step (n := m) hr (by omega)]

private def base6Rev : List (List ℕ) := List.replicate 57 [0, 0, 0, 0, 0, 0] ++ [[1, 0, 0, 0, 0, 0]]

private lemma base6Rev_correct :
    ∀ m < 58, (base6Rev.getD (57 - m) []).length = 6 ∧
      ∀ c < 6, (base6Rev.getD (57 - m) []).getD c 0 = oddRC 59 c m := by
  have hlen : ∀ m < 58, (base6Rev.getD (57 - m) []).length = 6 := by decide
  have hval : ∀ m < 58, ∀ c < 6,
      (base6Rev.getD (57 - m) []).getD c 0 = if m = 0 ∧ c = 0 then 1 else 0 := by decide
  intro m hm
  refine ⟨hlen m hm, fun c hc => ?_⟩
  rw [hval m hm c hc]
  by_cases hm0 : m = 0
  · subst hm0; simp [oddRC_zero]
  · simp only [hm0, false_and, ↓reduceIte]
    exact (oddRC_lt (by omega) (by omega)).symm

private def dpAll6Rev : ℕ → List (List (List ℕ))
  | 0 => [base6Rev]
  | s + 1 =>
    let prev := dpAll6Rev s
    buildR6Rev (59 - 2 * (s + 1)) (prev.headD []) 58 :: prev

private lemma dpAll6Rev_getD_le :
    ∀ t s, s ≤ t → (dpAll6Rev t).getD (t - s) [] = (dpAll6Rev s).headD [] := by
  intro t
  induction t with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0; rfl
  | succ t ih =>
    intro s hs
    by_cases hst : s = t + 1
    · subst hst; simp [dpAll6Rev]
    · have hle : s ≤ t := by omega
      have hsub : t + 1 - s = (t - s) + 1 := by omega
      rw [hsub, dpAll6Rev, List.getD_cons_succ]
      exact ih s hle

private lemma dpAll6Rev_correct :
    ∀ s ≤ 29, ∀ m < 58, (((dpAll6Rev s).headD []).getD (57 - m) []).length = 6 ∧
      ∀ c < 6, (((dpAll6Rev s).headD []).getD (57 - m) []).getD c 0 = oddRC (59 - 2 * s) c m := by
  intro s
  induction s with
  | zero =>
    intro _ m hm
    exact base6Rev_correct m hm
  | succ s ih =>
    intro hs m hm
    have hprev := ih (by omega)
    have hr : (59 - 2 * (s + 1)) % 2 = 1 := by omega
    have hstep : 59 - 2 * (s + 1) + 2 = 59 - 2 * s := by omega
    have hprev' : ∀ m < 58, (((dpAll6Rev s).headD []).getD (57 - m) []).length = 6 ∧
        ∀ c < 6, (((dpAll6Rev s).headD []).getD (57 - m) []).getD c 0 = oddRC (59 - 2 * (s + 1) + 2) c m := by
      rw [hstep]; exact hprev
    exact buildR6Rev_correct hr ((dpAll6Rev s).headD []) hprev' 58 le_rfl m hm

private def dpSmallRev : List (List (List ℕ)) := dpAll6Rev 29

private def smallOddRC (r c m : ℕ) : ℕ :=
  ((dpSmallRev.getD ((r - 1) / 2) []).getD (57 - m) []).getD c 0

private lemma smallOddRC_eq {r c m : ℕ} (hr : r % 2 = 1) (hrle : r ≤ 59) (hc : c < 6) (hm : m < 58) :
    smallOddRC r c m = oddRC r c m := by
  have hs : (59 - r) / 2 ≤ 29 := by omega
  have hdiff : (r - 1) / 2 = 29 - (59 - r) / 2 := by omega
  have heq : 59 - 2 * ((59 - r) / 2) = r := by omega
  rw [smallOddRC, dpSmallRev, hdiff, dpAll6Rev_getD_le 29 ((59 - r) / 2) hs]
  have h := (dpAll6Rev_correct ((59 - r) / 2) hs m hm).2 c hc
  rw [heq] at h
  exact h

private lemma cardA_zero_of_mul_gt {n k : ℕ} (hk : 1 ≤ k) (hgt : n < k * k + k) :
    cardA n k = 0 := by
  rw [cardA_eq hk]
  have hemp : IsEmpty (OddRC (2 * k + 1) k (n + k * k)) := by
    refine ⟨fun ⟨p, hge, hcard⟩ => ?_⟩
    have hsum : k * (2 * k + 1) ≤ p.parts.sum := by
      have h1 : p.parts.card * (2 * k + 1) ≤ p.parts.sum := by
        calc p.parts.card * (2 * k + 1)
            = (p.parts.map (fun _ => 2 * k + 1)).sum := by simp [Multiset.sum_replicate, smul_eq_mul]
          _ ≤ p.parts.sum := by
              have hle : ∀ x ∈ p.parts, 2 * k + 1 ≤ x := fun x hx => (hge x hx).2
              generalize p.parts = ms at hle
              induction ms using Multiset.induction_on with
              | empty => simp
              | cons a s ih =>
                simp only [Multiset.map_cons, Multiset.sum_cons]
                exact add_le_add (hle a (Multiset.mem_cons_self a s))
                  (ih (fun x hx => hle x (Multiset.mem_cons_of_mem hx)))
      exact le_trans (Nat.mul_le_mul_right _ hcard) h1
    rw [p.parts_sum] at hsum
    nlinarith
  exact Nat.card_eq_zero.mpr (Or.inl hemp)

private def smallCountA (n : ℕ) : ℕ :=
  smallOddRC 1 0 n +
    smallOddRC 3 1 (n + 1) + smallOddRC 5 2 (n + 4) + smallOddRC 7 3 (n + 9) +
    smallOddRC 9 4 (n + 16) + smallOddRC 11 5 (n + 25)

private def smallCountB (n : ℕ) : ℕ :=
  smallOddRC 1 0 n +
    (if 1 ≤ n then smallOddRC 1 1 (n - 1) else 0) +
    (if 4 ≤ n then smallOddRC 1 2 (n - 4) else 0) +
    (if 9 ≤ n then smallOddRC 1 3 (n - 9) else 0) +
    (if 16 ≤ n then smallOddRC 1 4 (n - 16) else 0) +
    (if 25 ≤ n then smallOddRC 1 5 (n - 25) else 0)

private lemma countPar_zero_eq_small {n : ℕ} (hn1 : 6 ≤ n) (hn2 : n ≤ 32) :
    countPar n 0 = smallCountA n := by
  rw [countPar_zero_eq, smallCountA]
  have hsub : ∑ k ∈ Finset.Icc 1 n, cardA n k = ∑ k ∈ Finset.Icc 1 5, cardA n k := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 5 ≤ n))]
    intro k hk hnot
    simp at hk hnot
    have hk6 : 6 ≤ k := by omega
    exact cardA_zero_of_mul_gt hk.1 (by nlinarith)
  rw [hsub]
  have h5 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [h5]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  rw [show oddCount n = smallOddRC 1 0 n from (smallOddRC_eq (by decide) (by omega) (by omega) (by omega)).symm]
  rw [cardA_eq (by omega), cardA_eq (by omega), cardA_eq (by omega), cardA_eq (by omega), cardA_eq (by omega)]
  rw [← smallOddRC_eq (r := 3) (c := 1) (m := n + 1) (by decide) (by omega) (by omega) (by omega),
      ← smallOddRC_eq (r := 5) (c := 2) (m := n + 4) (by decide) (by omega) (by omega) (by omega),
      ← smallOddRC_eq (r := 7) (c := 3) (m := n + 9) (by decide) (by omega) (by omega) (by omega),
      ← smallOddRC_eq (r := 9) (c := 4) (m := n + 16) (by decide) (by omega) (by omega) (by omega),
      ← smallOddRC_eq (r := 11) (c := 5) (m := n + 25) (by decide) (by omega) (by omega) (by omega)]
  ring

private lemma countPar_one_eq_small {n : ℕ} (hn1 : 6 ≤ n) (hn2 : n ≤ 32) :
    countPar n 1 = smallCountB n := by
  rw [countPar_one_eq, smallCountB]
  have hsub : ∑ k ∈ Finset.Icc 1 n, cardB n k = ∑ k ∈ Finset.Icc 1 5, cardB n k := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 5 ≤ n))]
    intro k hk hnot
    simp at hk hnot
    have hk6 : 6 ≤ k := by omega
    rw [cardB_eq hk.1]
    simp [show ¬ (k * k ≤ n) by nlinarith]
  rw [hsub]
  have h5 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [h5]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  rw [show oddCount n = smallOddRC 1 0 n from (smallOddRC_eq (by decide) (by omega) (by omega) (by omega)).symm]
  rw [cardB_eq (by omega), cardB_eq (by omega), cardB_eq (by omega), cardB_eq (by omega), cardB_eq (by omega)]
  rw [← smallOddRC_eq (r := 1) (c := 1) (m := n - 1) (by decide) (by omega) (by omega) (by omega),
      ← smallOddRC_eq (r := 1) (c := 2) (m := n - 4) (by decide) (by omega) (by omega) (by omega),
      ← smallOddRC_eq (r := 1) (c := 3) (m := n - 9) (by decide) (by omega) (by omega) (by omega),
      ← smallOddRC_eq (r := 1) (c := 4) (m := n - 16) (by decide) (by omega) (by omega) (by omega),
      ← smallOddRC_eq (r := 1) (c := 5) (m := n - 25) (by decide) (by omega) (by omega) (by omega)]
  ring

private lemma small_check_23 : 2 * smallCountA 23 < smallCountB 23 := by decide

private lemma small_check_25_32 : ∀ n < 33, 25 ≤ n → 2 * smallCountA n < smallCountB n := by decide

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro n hn
  change 2 * countPar n 0 < countPar n 1
  rcases hn with rfl | h25
  · rw [countPar_zero_eq_small (by omega) (by omega), countPar_one_eq_small (by omega) (by omega)]
    exact small_check_23
  · by_cases h67 : 67 ≤ n
    · exact solve_ge_67 h67
    · by_cases h33 : 33 ≤ n
      · exact solve_33_66 h33 (by omega)
      · rw [countPar_zero_eq_small (by omega) (by omega), countPar_one_eq_small (by omega) (by omega)]
        exact small_check_25_32 n (by omega) h25
