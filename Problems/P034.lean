import Mathlib.Combinatorics.Hypergraph.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

namespace P034

variable {α : Type*}

def RankEight (H : Hypergraph α) : Prop :=
  H.vertexSet.Finite ∧ (∀ e ∈ H.edgeSet, e.ncard = 8) ∧
  H.IsLinear ∧ H.edgeSet.Pairwise (fun e f => (e ∩ f).Nonempty)

def Transversal (H : Hypergraph α) (T : Set α) : Prop :=
  T ⊆ H.vertexSet ∧ ∀ e ∈ H.edgeSet, (T ∩ e).Nonempty

noncomputable def tau (H : Hypergraph α) : ℕ :=
  sInf {k | ∃ T, Transversal H T ∧ T.ncard = k}

/-- Finite systems can be relabelled on a finite ordinal. -/
noncomputable def c8 : ℝ :=
  sSup {x : ℝ | ∃ k : ℕ, ∃ H : Hypergraph (Fin k), RankEight H ∧
    H.edgeSet.Nonempty ∧ x = (tau H : ℝ) / (H.vertexSet.ncard + H.edgeSet.ncard : ℝ)}

lemma single_edge :
    ∃ H : Hypergraph (Fin 8), RankEight H ∧ H.vertexSet = Set.univ ∧
      H.edgeSet = {Set.univ} ∧ tau H = 1 := by
  let H : Hypergraph (Fin 8) := ⟨Set.univ, {Set.univ}, fun _ _ => Set.subset_univ _⟩
  refine ⟨H, ?_, rfl, rfl, ?_⟩
  · simp [RankEight, Hypergraph.IsLinear, H, Set.Pairwise]
  · have hw : ∃ T, Transversal H T ∧ T.ncard = 1 :=
      ⟨{0}, by simp [Transversal, H], by simp⟩
    unfold tau
    apply le_antisymm (Nat.sInf_le hw)
    apply le_csInf ⟨1, hw⟩
    rintro k ⟨T, ht, rfl⟩
    obtain ⟨x, hx, _⟩ := ht.2 Set.univ (by simp [H])
    exact (Set.ncard_pos (Set.toFinite T)).mpr ⟨x, hx⟩

lemma empty_edges (H : Hypergraph α) (h : H.edgeSet = ∅) :
    tau H = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold tau
  apply Nat.sInf_le
  exact ⟨∅, by simp [Transversal, h], by simp⟩

open Finset

section Comb

variable [DecidableEq α]

/-- A finite family of 8-sets meeting pairwise in exactly one point. -/
def Good (E : Finset (Finset α)) : Prop :=
  (∀ e ∈ E, e.card = 8) ∧ ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card = 1

/-- `E` can be covered by at most `k` points. -/
def Cov (E : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ T : Finset α, T.card ≤ k ∧ ∀ e ∈ E, ∃ x ∈ T, x ∈ e

def deg (E : Finset (Finset α)) (x : α) : ℕ := (E.filter (fun e => x ∈ e)).card

def rem (E : Finset (Finset α)) (x : α) : Finset (Finset α) := E.filter (fun e => x ∉ e)

lemma Good.sub {E F : Finset (Finset α)} (h : Good E) (hF : F ⊆ E) : Good F :=
  ⟨fun e he => h.1 e (hF he), fun e he f hf => h.2 e (hF he) f (hF hf)⟩

lemma rem_sub (E : Finset (Finset α)) (x : α) : rem E x ⊆ E := filter_subset _ _

lemma card_rem (E : Finset (Finset α)) (x : α) : (rem E x).card + deg E x = E.card := by
  unfold rem deg
  rw [add_comm]
  exact card_filter_add_card_filter_not _

lemma deg_sub {E F : Finset (Finset α)} (hF : F ⊆ E) (x : α) : deg F x ≤ deg E x :=
  card_le_card (filter_subset_filter _ hF)

lemma one_le_deg {E : Finset (Finset α)} {e : Finset α} {x : α} (he : e ∈ E) (hx : x ∈ e) :
    1 ≤ deg E x :=
  card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩⟩

lemma deg_rem_of {E : Finset (Finset α)} {y z : α} (hyz : ∀ e ∈ E, ¬ (y ∈ e ∧ z ∈ e)) :
    deg (rem E y) z = deg E z := by
  unfold deg rem
  congr 1
  ext g
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hg, -⟩, hz⟩
    exact ⟨hg, hz⟩
  · rintro ⟨hg, hz⟩
    exact ⟨⟨hg, fun hy => hyz g hg ⟨hy, hz⟩⟩, hz⟩

lemma Cov.step {E : Finset (Finset α)} {k : ℕ} (x : α) (h : Cov (rem E x) k) :
    Cov E (k + 1) := by
  obtain ⟨T, hT, hc⟩ := h
  refine ⟨insert x T, (card_insert_le _ _).trans (by omega), fun e he => ?_⟩
  by_cases hx : x ∈ e
  · exact ⟨x, mem_insert_self _ _, hx⟩
  · obtain ⟨y, hy, hye⟩ := hc e (mem_filter.mpr ⟨he, hx⟩)
    exact ⟨y, mem_insert_of_mem hy, hye⟩

lemma Good.meet {E : Finset (Finset α)} (h : Good E) {e f : Finset α} (he : e ∈ E)
    (hf : f ∈ E) : ∃ x, x ∈ e ∧ x ∈ f := by
  by_cases hef : e = f
  · subst hef
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [h.1 e he]; norm_num : 0 < e.card)
    exact ⟨x, hx, hx⟩
  · obtain ⟨x, hx⟩ := card_pos.mp (by rw [h.2 e he f hf hef]; norm_num : 0 < (e ∩ f).card)
    exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩

lemma Good.uniq {E : Finset (Finset α)} (h : Good E) {e f : Finset α} (he : e ∈ E)
    (hf : f ∈ E) (hef : e ≠ f) {x y : α}
    (hx : x ∈ e) (hxf : x ∈ f) (hy : y ∈ e) (hyf : y ∈ f) : x = y := by
  obtain ⟨z, hz⟩ := card_eq_one.mp (h.2 e he f hf hef)
  have h1 : x ∈ e ∩ f := mem_inter.mpr ⟨hx, hxf⟩
  have h2 : y ∈ e ∩ f := mem_inter.mpr ⟨hy, hyf⟩
  rw [hz, mem_singleton] at h1 h2
  rw [h1, h2]

lemma cov_pair : ∀ (k : ℕ) (E : Finset (Finset α)), Good E → E.card ≤ 2 * k → Cov E k := by
  intro k
  induction k with
  | zero =>
    intro E _ hc
    refine ⟨∅, by simp, fun e he => ?_⟩
    have : E = ∅ := card_eq_zero.mp (by omega)
    simp [this] at he
  | succ k ih =>
    intro E hE hc
    rcases E.eq_empty_or_nonempty with h0 | ⟨e, he⟩
    · exact ⟨∅, by simp, by simp [h0]⟩
    have key : ∃ x, E.card ≤ 2 * k + deg E x := by
      by_cases h2 : ∃ f ∈ E, f ≠ e
      · obtain ⟨f, hf, hfe⟩ := h2
        obtain ⟨x, hxe, hxf⟩ := hE.meet he hf
        refine ⟨x, ?_⟩
        have hsub : ({e, f} : Finset (Finset α)) ⊆ E.filter (fun g => x ∈ g) := by
          intro g hg
          rw [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact mem_filter.mpr ⟨he, hxe⟩
          · exact mem_filter.mpr ⟨hf, hxf⟩
        have : 2 ≤ deg E x := by
          have := card_le_card hsub
          rw [card_pair (Ne.symm hfe)] at this
          exact this
        omega
      · push Not at h2
        obtain ⟨x, hx, -⟩ := hE.meet he he
        refine ⟨x, ?_⟩
        have : E.card ≤ 1 := card_le_one.mpr (fun a ha b hb => (h2 a ha).trans (h2 b hb).symm)
        have := one_le_deg he hx
        omega
    obtain ⟨x, hx⟩ := key
    apply Cov.step x
    apply ih _ (hE.sub (rem_sub E x))
    have := card_rem E x
    omega

lemma cov_rem {E : Finset (Finset α)} (h : Good E) (x : α) (k : ℕ)
    (hc : E.card ≤ 2 * k + deg E x) : Cov E (k + 1) := by
  apply Cov.step x
  apply cov_pair k _ (h.sub (rem_sub E x))
  have := card_rem E x
  omega

lemma dcount (s : Finset α) (E : Finset (Finset α)) :
    ∑ x ∈ s, deg E x = ∑ f ∈ E, (s ∩ f).card := by
  simp only [deg, card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun f _ => ?_)
  rw [← card_filter, filter_mem_eq_inter]

lemma sum_deg {E : Finset (Finset α)} (h : Good E) {e : Finset α} (he : e ∈ E) :
    ∑ x ∈ e, deg E x = E.card + 7 := by
  rw [dcount]
  have : ∀ f ∈ E, (e ∩ f).card = 1 + if f = e then 7 else 0 := by
    intro f hf
    by_cases hfe : f = e
    · subst hfe
      simp [h.1 f hf]
    · simp [hfe, h.2 e he f hf (Ne.symm hfe)]
  rw [sum_congr rfl this, sum_add_distrib]
  simp [he]

lemma exists_big {E : Finset (Finset α)} (h : Good E) {e : Finset α} (he : e ∈ E) (c : ℕ)
    (hc : 8 * c < E.card + 15) : ∃ x ∈ e, c ≤ deg E x := by
  by_contra hn
  push Not at hn
  have : ∑ x ∈ e, deg E x ≤ ∑ x ∈ e, (c - 1) :=
    sum_le_sum (fun x hx => by have := hn x hx; omega)
  rw [sum_deg h he, sum_const, h.1 e he, smul_eq_mul] at this
  omega

lemma all_eq {E : Finset (Finset α)} (h : Good E) {e : Finset α} (he : e ∈ E) (c : ℕ)
    (hle : ∀ x ∈ e, deg E x ≤ c) (hc : E.card + 7 = 8 * c) : ∀ x ∈ e, deg E x = c := by
  intro x hx
  by_contra hne
  have hlt : deg E x < c := lt_of_le_of_ne (hle x hx) hne
  have : ∑ y ∈ e, deg E y < ∑ y ∈ e, c := sum_lt_sum hle ⟨x, hx, hlt⟩
  rw [sum_deg h he, sum_const, h.1 e he, smul_eq_mul] at this
  omega

/-- Two disjoint triples (Lemma 2 of the informal proof, in degree language). -/
lemma tdt {E : Finset (Finset α)} (h : Good E) (_hmax : ∀ x, deg E x ≤ 3)
    (hev : Even E.card) (h10 : 10 ≤ E.card) (htri : ∀ e ∈ E, ∃ x ∈ e, deg E x = 3) :
    ∃ x y, deg E x = 3 ∧ deg E y = 3 ∧ ∀ e ∈ E, ¬ (x ∈ e ∧ y ∈ e) := by
  by_contra hn
  push Not at hn
  by_cases ha : ∃ e ∈ E, 3 ≤ (e.filter (fun p => deg E p = 3)).card
  · obtain ⟨e, he, h3⟩ := ha
    have hp : ∃ p ∈ e, deg E p ≠ 3 ∧ 2 ≤ deg E p := by
      by_contra hq
      push Not at hq
      have hs := sum_deg h he
      rw [← sum_filter_add_sum_filter_not e (fun p => deg E p = 3)] at hs
      have h1 : ∑ x ∈ e.filter (fun p => deg E p = 3), deg E x
          = ∑ x ∈ e.filter (fun p => deg E p = 3), 3 :=
        sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
      have h2 : ∑ x ∈ e.filter (fun p => ¬ deg E p = 3), deg E x
          = ∑ x ∈ e.filter (fun p => ¬ deg E p = 3), 1 := by
        apply sum_congr rfl
        intro x hx
        rw [mem_filter] at hx
        have := hq x hx.1 hx.2
        have := one_le_deg he hx.1
        omega
      rw [h1, h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hs
      have hc := card_filter_add_card_filter_not (s := e) (fun p => deg E p = 3)
      rw [h.1 e he] at hc
      obtain ⟨r, hr⟩ := hev
      omega
    obtain ⟨p, hpe, hp3, hp2⟩ := hp
    have hg : ∃ g ∈ E, g ≠ e ∧ p ∈ g := by
      by_contra hg
      push Not at hg
      have hsub : E.filter (fun g => p ∈ g) ⊆ {e} := by
        intro g hg'
        rw [mem_filter] at hg'
        rw [mem_singleton]
        by_contra hne
        exact hg g hg'.1 hne hg'.2
      have := card_le_card hsub
      rw [card_singleton] at this
      unfold deg at hp2
      omega
    obtain ⟨g, hg, hge, hpg⟩ := hg
    obtain ⟨y, hyg, hy3⟩ := htri g hg
    have hye : y ∉ e := by
      intro hye
      have := h.uniq he hg (Ne.symm hge) hye hyg hpe hpg
      subst this
      exact hp3 hy3
    have hq : ∀ q ∈ e.filter (fun p => deg E p = 3), ∃ k ∈ E, q ∈ k ∧ y ∈ k :=
      fun q hq => hn q y (mem_filter.mp hq).2 hy3
    choose! k hkE hqk hyk using hq
    have hmaps : ∀ q ∈ e.filter (fun p => deg E p = 3),
        k q ∈ (E.filter (fun f => y ∈ f)).erase g := by
      intro q hq
      have hqe : q ∈ e := (mem_filter.mp hq).1
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hkE q hq, hyk q hq⟩⟩
      intro hkg
      have hqg : q ∈ g := by rw [← hkg]; exact hqk q hq
      have := h.uniq he hg (Ne.symm hge) hqe hqg hpe hpg
      subst this
      exact hp3 (mem_filter.mp hq).2
    have hinj : Set.InjOn k ↑(e.filter (fun p => deg E p = 3)) := by
      intro q hq r hr hqr
      have hq' : q ∈ e.filter (fun p => deg E p = 3) := hq
      have hr' : r ∈ e.filter (fun p => deg E p = 3) := hr
      have hke : e ≠ k q := fun hke => hye (by rw [hke]; exact hyk q hq')
      have hrk : r ∈ k q := by rw [hqr]; exact hqk r hr'
      exact h.uniq he (hkE q hq') hke (mem_filter.mp hq').1 (hqk q hq') (mem_filter.mp hr').1 hrk
    have := card_le_card_of_injOn k (fun q hq => hmaps q hq) hinj
    rw [card_erase_of_mem (mem_filter.mpr ⟨hg, hyg⟩)] at this
    unfold deg at hy3
    omega
  · push Not at ha
    obtain ⟨e0, he0⟩ := card_pos.mp (by omega : 0 < E.card)
    obtain ⟨x, -, hx3⟩ := htri e0 he0
    have hAc : (E.filter (fun a => x ∈ a)).card = 3 := hx3
    have hsub : E ⊆ E.filter (fun a => x ∈ a) ∪ (E.filter (fun a => x ∈ a)).biUnion
        (fun a => ((a.filter (fun p => deg E p = 3)).erase x).biUnion
          (fun y => (E.filter (fun f => y ∈ f)).erase a)) := by
      intro g hg
      by_cases hxg : x ∈ g
      · exact mem_union_left _ (mem_filter.mpr ⟨hg, hxg⟩)
      obtain ⟨y, hyg, hy3⟩ := htri g hg
      obtain ⟨a, ha', hxa, hya⟩ := hn x y hx3 hy3
      apply mem_union_right
      simp only [mem_biUnion]
      refine ⟨a, mem_filter.mpr ⟨ha', hxa⟩, y,
        mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hya, hy3⟩⟩,
        mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hg, hyg⟩⟩⟩
      · rintro rfl
        exact hxg hyg
      · rintro rfl
        exact hxg hxa
    have hB : ((E.filter (fun a => x ∈ a)).biUnion
        (fun a => ((a.filter (fun p => deg E p = 3)).erase x).biUnion
          (fun y => (E.filter (fun f => y ∈ f)).erase a))).card ≤ 6 := by
      refine card_biUnion_le.trans ?_
      have : ∀ a ∈ E.filter (fun a => x ∈ a),
          (((a.filter (fun p => deg E p = 3)).erase x).biUnion
            (fun y => (E.filter (fun f => y ∈ f)).erase a)).card ≤ 2 := by
        intro a haA
        have haE := (mem_filter.mp haA).1
        have hxa := (mem_filter.mp haA).2
        refine card_biUnion_le.trans ?_
        have h1 : ((a.filter (fun p => deg E p = 3)).erase x).card ≤ 1 := by
          rw [card_erase_of_mem (mem_filter.mpr ⟨hxa, hx3⟩)]
          have := ha a haE
          omega
        have h2 : ∀ y ∈ (a.filter (fun p => deg E p = 3)).erase x,
            ((E.filter (fun f => y ∈ f)).erase a).card ≤ 2 := by
          intro y hy
          have hy' := mem_filter.mp (mem_of_mem_erase hy)
          rw [card_erase_of_mem (mem_filter.mpr ⟨haE, hy'.1⟩)]
          have := hy'.2
          unfold deg at this
          omega
        calc _ ≤ ∑ y ∈ (a.filter (fun p => deg E p = 3)).erase x, 2 := sum_le_sum h2
          _ ≤ 2 := by rw [sum_const, smul_eq_mul]; omega
      calc _ ≤ ∑ a ∈ E.filter (fun a => x ∈ a), 2 := sum_le_sum this
        _ = 6 := by rw [sum_const, hAc, smul_eq_mul]
    have := card_le_card hsub
    have := card_union_le (E.filter (fun a => x ∈ a)) ((E.filter (fun a => x ∈ a)).biUnion
        (fun a => ((a.filter (fun p => deg E p = 3)).erase x).biUnion
          (fun y => (E.filter (fun f => y ∈ f)).erase a)))
    omega

lemma cov13 {E : Finset (Finset α)} (h : Good E) (hc : E.card ≤ 13) : Cov E 5 := by
  by_cases h10 : E.card ≤ 10
  · exact cov_pair 5 E h (by omega)
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < E.card)
  by_cases hbig : ∃ x, E.card ≤ 8 + deg E x
  · obtain ⟨x, hx⟩ := hbig
    exact cov_rem h x 4 (by omega)
  push Not at hbig
  have hn11 : E.card ≠ 11 := by
    intro h11
    obtain ⟨x, -, hx⟩ := exists_big h he 3 (by omega)
    have := hbig x
    omega
  by_cases h4 : ∃ x, deg E x = 4
  · obtain ⟨x, hx⟩ := h4
    have hRg : Good (rem E x) := h.sub (rem_sub E x)
    have hRc : (rem E x).card = 9 := by
      have := card_rem E x
      have := hbig x
      omega
    by_cases h3 : ∃ y, 3 ≤ deg (rem E x) y
    · obtain ⟨y, hy⟩ := h3
      exact Cov.step x (cov_rem hRg y 3 (by omega))
    push Not at h3
    exfalso
    obtain ⟨f, hf⟩ : (E.filter (fun g => x ∈ g)).Nonempty :=
      card_pos.mp (by unfold deg at hx; omega)
    rw [mem_filter] at hf
    have hfR : f ∉ rem E x := fun hfR => (mem_filter.mp hfR).2 hf.2
    have hsum : ∑ y ∈ f, deg (rem E x) y = (rem E x).card := by
      rw [dcount, card_eq_sum_ones (rem E x)]
      apply sum_congr rfl
      intro g hg
      exact h.2 f hf.1 g (rem_sub E x hg) (fun hfg => hfR (hfg ▸ hg))
    have hev : ∀ y ∈ f, deg (rem E x) y = 2 * (deg (rem E x) y / 2) := by
      intro y _
      by_cases h0 : deg (rem E x) y = 0
      · rw [h0]
      obtain ⟨g, hg⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      rw [mem_filter] at hg
      rw [all_eq hRg hg.1 2 (fun z _ => by have := h3 z; omega) (by omega) y hg.2]
    rw [sum_congr rfl hev, ← mul_sum, hRc] at hsum
    omega
  push Not at h4
  have hmax : ∀ x, deg E x ≤ 3 := by
    intro x
    have := hbig x
    have := h4 x
    omega
  obtain ⟨x, -, hx3⟩ := exists_big h he 3 (by omega)
  have hx : deg E x = 3 := le_antisymm (hmax x) hx3
  by_cases h12 : E.card = 12
  · obtain ⟨y, z, hy, hz, hyz⟩ := tdt h hmax ⟨6, by omega⟩ (by omega) (fun g hg => by
        obtain ⟨w, hw, hw3⟩ := exists_big h hg 3 (by omega)
        exact ⟨w, hw, le_antisymm (hmax w) hw3⟩)
    apply Cov.step y
    have := card_rem E y
    exact cov_rem (h.sub (rem_sub E y)) z 3 (by rw [deg_rem_of hyz]; omega)
  · have hRg : Good (rem E x) := h.sub (rem_sub E x)
    have hRc : (rem E x).card = 10 := by
      have := card_rem E x
      omega
    have hRmax : ∀ w, deg (rem E x) w ≤ 3 := fun w => (deg_sub (rem_sub E x) w).trans (hmax w)
    obtain ⟨y, z, hy, hz, hyz⟩ := tdt hRg hRmax ⟨5, by omega⟩ (by omega) (fun g hg => by
        obtain ⟨w, hw, hw3⟩ := exists_big hRg hg 3 (by omega)
        exact ⟨w, hw, le_antisymm (hRmax w) hw3⟩)
    apply Cov.step x
    apply Cov.step y
    have := card_rem (rem E x) y
    exact cov_rem (hRg.sub (rem_sub _ y)) z 2 (by rw [deg_rem_of hyz]; omega)

lemma cov16 {E : Finset (Finset α)} (h : Good E) (hc : E.card ≤ 16) : Cov E 6 := by
  by_cases h12 : E.card ≤ 12
  · exact cov_pair 6 E h (by omega)
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < E.card)
  obtain ⟨x, -, hx⟩ := exists_big h he 3 (by omega)
  apply Cov.step x
  exact cov13 (h.sub (rem_sub E x)) (by have := card_rem E x; omega)

lemma cov21 {E : Finset (Finset α)} (h : Good E) (hc : E.card ≤ 21) : Cov E 7 := by
  by_cases h14 : E.card ≤ 14
  · exact cov_pair 7 E h (by omega)
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < E.card)
  by_cases hbig : ∃ x, E.card ≤ 16 + deg E x
  · obtain ⟨x, hx⟩ := hbig
    exact Cov.step x (cov16 (h.sub (rem_sub E x)) (by have := card_rem E x; omega))
  push Not at hbig
  have h21 : E.card = 21 := by
    by_contra hne
    by_cases h17 : E.card ≤ 17
    · obtain ⟨x, -, hx⟩ := exists_big h he 3 (by omega)
      have := hbig x
      omega
    · obtain ⟨x, -, hx⟩ := exists_big h he 4 (by omega)
      have := hbig x
      omega
  obtain ⟨x, -, hx⟩ := exists_big h he 4 (by omega)
  have hx4 : deg E x = 4 := by
    have := hbig x
    omega
  have hRg : Good (rem E x) := h.sub (rem_sub E x)
  have hRc : (rem E x).card = 17 := by
    have := card_rem E x
    omega
  by_cases h4 : ∃ y, 4 ≤ deg (rem E x) y
  · obtain ⟨y, hy⟩ := h4
    exact Cov.step x (Cov.step y (cov13 (hRg.sub (rem_sub _ y))
      (by have := card_rem (rem E x) y; omega)))
  push Not at h4
  exfalso
  have hall : ∀ y ∈ (rem E x).biUnion id, deg (rem E x) y = 3 := by
    intro y hy
    obtain ⟨g, hg, hyg⟩ := mem_biUnion.mp hy
    exact all_eq hRg hg 3 (fun z _ => by have := h4 z; omega) (by omega) y hyg
  have hsum : ∑ y ∈ (rem E x).biUnion id, deg (rem E x) y = (rem E x).card * 8 := by
    rw [dcount]
    rw [sum_congr rfl (fun g hg => (show ((rem E x).biUnion id ∩ g).card = 8 by
      rw [inter_eq_right.mpr (show g ⊆ (rem E x).biUnion id from subset_biUnion_of_mem id hg)]
      exact hRg.1 g hg))]
    rw [sum_const, smul_eq_mul]
  rw [sum_congr rfl hall, sum_const, smul_eq_mul, hRc] at hsum
  omega

end Comb

section Main

open scoped Classical

private noncomputable def inc (e : Set α) (x : α) : ℕ := if x ∈ e then 1 else 0

private lemma moments (H : Hypergraph α) (hr : RankEight H)
    (E : Finset (Set α)) (sub : ∀ e ∈ E, e ∈ H.edgeSet) (a : ℕ) :
    (2*a+1)*(E.card*8) ≤ E.card*(E.card+7) + H.vertexSet.ncard*(a*(a+1)) := by
  let V := hr.1.toFinset
  let d := fun x => ∑ e ∈ E, inc e x
  have row (e : Set α) (he : e ∈ E) : ∑ x ∈ V, inc e x = 8 := by
    have eq : (↑(V.filter fun x => x ∈ e) : Set α) = e := by
      ext x
      simp [V, and_iff_right_of_imp (show x ∈ e → x ∈ H.vertexSet from
        fun hx => H.subset_vertexSet_of_mem_edgeSet' (sub e he) hx)]
    rw [← hr.2.1 e (sub e he)]
    unfold inc
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset, eq]
  have first : ∑ x ∈ V, d x = E.card*8 := by
    unfold d
    rw [sum_comm, sum_congr rfl row]
    simp
  have dot (e : Set α) (he : e ∈ E) (f : Set α) (hf : f ∈ E) :
      ∑ x ∈ V, inc e x * inc f x = 1 + (if f = e then 7 else 0) := by
    by_cases h : e = f
    · subst f
      have hsq : ∀ x, inc e x * inc e x = inc e x := fun x => by
        unfold inc
        split_ifs <;> simp
      simp [hsq, row e he]
    obtain ⟨x,hx⟩ := hr.2.2.2 (sub e he) (sub f hf) h
    have hv : x ∈ V := by
      simpa [V] using H.subset_vertexSet_of_mem_edgeSet' (sub e he) hx.1
    rw [sum_eq_single_of_mem x hv]
    · simp [inc,hx.1,hx.2,Ne.symm h]
    intro y _ hy
    by_cases ye : y ∈ e
    · have yf : y ∉ f := fun yf => hy (hr.2.2.1 (sub e he) (sub f hf) h ⟨ye,yf⟩ hx)
      simp [inc,yf]
    simp [inc,ye]
  have inner : ∀ e ∈ E, ∑ x ∈ V, ∑ f ∈ E, inc e x * inc f x = E.card + 7 := by
    intro e he
    rw [sum_comm, sum_congr rfl (dot e he), sum_add_distrib]
    simp [he]
  have second : ∑ x ∈ V, d x * d x = E.card*(E.card+7) := by
    calc ∑ x ∈ V, d x * d x = ∑ x ∈ V, ∑ e ∈ E, ∑ f ∈ E, inc e x * inc f x := by
          simp only [d, sum_mul_sum]
      _ = ∑ e ∈ E, ∑ x ∈ V, ∑ f ∈ E, inc e x * inc f x := sum_comm
      _ = ∑ e ∈ E, (E.card + 7) := sum_congr rfl inner
      _ = E.card*(E.card+7) := by rw [sum_const, smul_eq_mul]
  have aux : ∀ k : ℕ, (2*a+1)*k ≤ k*k + a*(a+1) := by
    intro k
    rcases le_or_gt k a with h|h
    · nlinarith
    · nlinarith [Nat.succ_le_of_lt h]
  have h := sum_le_sum (s := V) (fun x _ => aux (d x))
  rw [← mul_sum, first, sum_add_distrib, second, sum_const, smul_eq_mul] at h
  simpa [V, Set.ncard_eq_toFinset_card _ hr.1] using h

private def threshold : ℕ → ℕ
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 7
  | 5 => 9
  | 6 => 14
  | 7 => 17
  | 8 => 22
  | _ => 0

private lemma edge_bound (H : Hypergraph α) (hr : RankEight H) (ht : tau H ≤ 8) :
    threshold (tau H) ≤ H.edgeSet.ncard := by
  have fin : H.edgeSet.Finite := hr.1.powerset.subset fun _ he =>
    H.subset_vertexSet_of_mem_edgeSet' he
  set V := hr.1.toFinset with hV
  set toF : Set α → Finset α := fun e => V.filter (· ∈ e) with htoF
  have coeF : ∀ e ∈ H.edgeSet, (↑(toF e) : Set α) = e := by
    intro e he
    ext x
    simp only [htoF, hV, coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨H.subset_vertexSet_of_mem_edgeSet' he h, h⟩⟩
  set E := fin.toFinset.image toF with hE
  have hinj : Set.InjOn toF H.edgeSet := fun e he f hf hef => by
    rw [← coeF e he, ← coeF f hf, hef]
  have hEc : E.card = H.edgeSet.ncard := by
    rw [hE, card_image_of_injOn (by simpa using hinj), Set.ncard_eq_toFinset_card _ fin]
  have hG : Good E := by
    constructor
    · intro e he
      obtain ⟨e', he', rfl⟩ := mem_image.mp he
      rw [Set.Finite.mem_toFinset] at he'
      rw [← Set.ncard_coe_finset, coeF e' he', hr.2.1 e' he']
    · intro e he f hf hef
      obtain ⟨e', he', rfl⟩ := mem_image.mp he
      obtain ⟨f', hf', rfl⟩ := mem_image.mp hf
      rw [Set.Finite.mem_toFinset] at he' hf'
      have hne : e' ≠ f' := fun h => hef (h ▸ rfl)
      rw [← Set.ncard_coe_finset, coe_inter, coeF e' he', coeF f' hf']
      obtain ⟨x, hx⟩ := hr.2.2.2 he' hf' hne
      rw [Set.ncard_eq_one]
      exact ⟨x, (hr.2.2.1 he' hf' hne).eq_singleton_of_mem hx⟩
  have tau_le : ∀ k, Cov E k → tau H ≤ k := by
    rintro k ⟨T, hT, hcov⟩
    have htr : Transversal H (↑(T.filter (· ∈ H.vertexSet))) := by
      refine ⟨fun x hx => (mem_filter.mp hx).2, fun e he => ?_⟩
      obtain ⟨x, hxT, hxe⟩ := hcov (toF e) (mem_image_of_mem _ (by simpa using he))
      have hx' : x ∈ e := by
        rw [← coeF e he]
        exact hxe
      exact ⟨x, mem_filter.mpr ⟨hxT, H.subset_vertexSet_of_mem_edgeSet' he hx'⟩, hx'⟩
    calc tau H ≤ (↑(T.filter (· ∈ H.vertexSet)) : Set α).ncard := Nat.sInf_le ⟨_, htr, rfl⟩
      _ = (T.filter (· ∈ H.vertexSet)).card := Set.ncard_coe_finset _
      _ ≤ T.card := card_le_card (filter_subset _ _)
      _ ≤ k := hT
  rw [← hEc]
  by_contra hlt
  push Not at hlt
  generalize tau H = t at ht tau_le hlt
  interval_cases t <;> simp only [threshold] at hlt
  · omega
  · have := tau_le 0 (cov_pair 0 E hG (by omega)); omega
  · have := tau_le 1 (cov_pair 1 E hG (by omega)); omega
  · have := tau_le 2 (cov_pair 2 E hG (by omega)); omega
  · have := tau_le 3 (cov_pair 3 E hG (by omega)); omega
  · have := tau_le 4 (cov_pair 4 E hG (by omega)); omega
  · have := tau_le 5 (cov13 hG (by omega)); omega
  · have := tau_le 6 (cov16 hG (by omega)); omega
  · have := tau_le 7 (cov21 hG (by omega)); omega

private lemma bound (H : Hypergraph α) (hr : RankEight H) :
    9 * tau H ≤ H.vertexSet.ncard + H.edgeSet.ncard := by
  by_cases h : H.edgeSet = ∅
  · simp [empty_edges H h]
  obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.mp h
  have ht : tau H ≤ 8 := by
    unfold tau
    apply Nat.sInf_le
    refine ⟨e, ⟨H.subset_vertexSet_of_mem_edgeSet' he, ?_⟩, hr.2.1 e he⟩
    intro f hf
    by_cases eq : e = f
    · subst f
      rw [Set.inter_self]
      apply Set.ne_empty_iff_nonempty.mp
      intro hz
      have := hr.2.1 e he
      simp [hz] at this
    exact hr.2.2.2 he hf eq
  have hm := edge_bound H hr ht
  have fin : H.edgeSet.Finite := hr.1.powerset.subset fun _ he =>
    H.subset_vertexSet_of_mem_edgeSet' he
  obtain ⟨E,hs,hc⟩ := exists_subset_card_eq
    (show threshold (tau H) ≤ fin.toFinset.card by
      rwa [← Set.ncard_eq_toFinset_card _ fin])
  have mom := moments H hr E (fun _ he => (Set.Finite.mem_toFinset fin).mp (hs he))
  rw [hc] at mom
  have h1 := mom 1
  have h2 := mom 2
  have h3 := mom 3
  generalize tau H = t at *
  interval_cases t <;> norm_num [threshold] at h1 h2 h3 hm ⊢ <;> omega

/-- Partial result for Shan 8.3. The inequality and sharp coefficient are
covered at rank eight only. Ranks nine and above and the limit are outside scope. -/
theorem main_theorem :
    (∀ H : Hypergraph α, RankEight H →
      9 * tau H ≤ H.vertexSet.ncard + H.edgeSet.ncard) ∧
    c8 = 1 / 9 := by
  refine ⟨fun H h => bound H h, ?_⟩
  unfold c8
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨H, hr, hv, he, ht⟩ := single_edge
    refine ⟨8, H, hr, by simp [he], ?_⟩
    norm_num [ht, hv, he]
  · rintro x ⟨k, H, hr, he, rfl⟩
    have hm : 0 < H.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr he
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast bound H hr

end Main

/-- Edges of the sample: the dual of a Steiner triple system on 15 points
with one triple removed. -/
def sE : Fin 15 → Finset (Fin 56) :=
  ![{0, 1, 2, 3, 4, 5, 34, 36}, {0, 6, 7, 8, 9, 10, 11, 37}, {0, 12, 13, 14, 15, 16, 17, 38},
    {6, 12, 18, 19, 20, 21, 34, 35}, {7, 13, 22, 23, 24, 25, 35, 36},
    {1, 6, 13, 26, 27, 28, 29, 39}, {1, 7, 12, 30, 31, 32, 33, 40},
    {2, 8, 14, 18, 22, 26, 30, 41}, {2, 9, 15, 19, 23, 27, 31, 42},
    {3, 8, 15, 20, 24, 28, 32, 43}, {3, 9, 14, 21, 25, 29, 33, 44},
    {4, 10, 16, 18, 23, 28, 33, 45}, {4, 11, 17, 19, 22, 29, 32, 46},
    {5, 10, 17, 20, 25, 26, 31, 47}, {5, 11, 16, 21, 24, 27, 30, 48}]

def sV : Finset (Fin 56) := univ.filter (fun x => x.val < 49)

def sH : Hypergraph (Fin 56) where
  vertexSet := ↑sV
  edgeSet := Set.range (fun i => (↑(sE i) : Set (Fin 56)))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨i, rfl⟩
    exact coe_subset.mpr (by revert i; decide +kernel)

/-- The sampled minimum margin 19 at 15 edges requires 49 vertices
when the cover number is five. -/
lemma sample_fifteen :
    ∃ H : Hypergraph (Fin 56), RankEight H ∧ H.edgeSet.ncard = 15 ∧
      H.vertexSet.ncard = 49 ∧ tau H = 5 := by
  have hcard : ∀ i, (sE i).card = 8 := by decide +kernel
  have hint : ∀ i j, i ≠ j → (sE i ∩ sE j).card = 1 := by decide +kernel
  have hinj : Function.Injective (fun i => (↑(sE i) : Set (Fin 56))) := by
    intro i j hij
    by_contra hne
    have := hint i j hne
    rw [coe_injective hij, inter_self, hcard] at this
    omega
  have hsing : ∀ i j, i ≠ j → ∃ x, (↑(sE i) ∩ ↑(sE j) : Set (Fin 56)) = {x} := by
    intro i j hij
    obtain ⟨x, hx⟩ := card_eq_one.mp (hint i j hij)
    exact ⟨x, by rw [← coe_inter, hx, coe_singleton]⟩
  have hT : Transversal sH (↑({0, 18, 24, 29, 31} : Finset (Fin 56))) := by
    refine ⟨coe_subset.mpr (by decide +kernel), ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [← coe_inter, coe_nonempty]
    revert i
    decide +kernel
  refine ⟨sH, ⟨Set.toFinite _, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [Set.ncard_coe_finset, hcard]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    obtain ⟨x, hx⟩ := hsing i j hij
    rw [hx]
    exact Set.subsingleton_singleton
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    obtain ⟨x, hx⟩ := hsing i j hij
    rw [hx]
    exact Set.singleton_nonempty x
  · show (Set.range _).ncard = 15
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · show (↑sV : Set (Fin 56)).ncard = 49
    rw [Set.ncard_coe_finset]
    decide +kernel
  · unfold tau
    have h5 : (5 : ℕ) ∈ {k | ∃ T, Transversal sH T ∧ T.ncard = k} :=
      ⟨_, hT, by rw [Set.ncard_coe_finset]; decide +kernel⟩
    apply le_antisymm (Nat.sInf_le h5)
    · apply le_csInf ⟨5, h5⟩
      rintro k ⟨T, hT', rfl⟩
      have hdeg : ∀ x : Fin 56, (univ.filter (fun i : Fin 15 => x ∈ sE i)).card ≤ 3 := by
        decide +kernel
      have hmeet : ∀ i : Fin 15, 1 ≤ ((Set.toFinite T).toFinset.filter (fun x => x ∈ sE i)).card := by
        intro i
        obtain ⟨x, hxT, hxe⟩ := hT'.2 _ ⟨i, rfl⟩
        exact card_pos.mpr ⟨x, mem_filter.mpr ⟨(Set.toFinite T).mem_toFinset.mpr hxT, hxe⟩⟩
      have key : ∑ x ∈ (Set.toFinite T).toFinset, (univ.filter (fun i : Fin 15 => x ∈ sE i)).card
          = ∑ i : Fin 15, ((Set.toFinite T).toFinset.filter (fun x => x ∈ sE i)).card := by
        simp only [card_filter]
        exact sum_comm
      have h1 : 15 ≤ ∑ i : Fin 15, ((Set.toFinite T).toFinset.filter (fun x => x ∈ sE i)).card :=
        calc 15 = ∑ _i : Fin 15, 1 := by simp
          _ ≤ _ := sum_le_sum (fun i _ => hmeet i)
      have h2 : ∑ x ∈ (Set.toFinite T).toFinset, (univ.filter (fun i : Fin 15 => x ∈ sE i)).card
          ≤ (Set.toFinite T).toFinset.card * 3 :=
        calc _ ≤ ∑ _x ∈ (Set.toFinite T).toFinset, 3 := sum_le_sum (fun x _ => hdeg x)
          _ = _ := by rw [sum_const, smul_eq_mul]
      rw [Set.ncard_eq_toFinset_card T (Set.toFinite T)]
      omega

end P034
