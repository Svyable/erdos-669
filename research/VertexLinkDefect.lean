import Mathlib
import Solution

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators Classical EuclideanGeometry
open Finset

namespace Erdos669.VertexLink
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Retain the actual trace of every selected line, not only its size.
Two distinct vertices may belong together to at most one block. -/
structure LinearPacking (V : Finset α) (L : Finset β) (B : β → Finset α) : Prop where
  inside : ∀ i∈L, B i ⊆ V
  unique : ∀ i∈L, ∀ j∈L, ∀ x∈B i, ∀ y∈B i,
    x∈B j → y∈B j → x≠y → i=j

def incident (L : Finset β) (B : β → Finset α) (x : α) : Finset β :=
  L.filter fun i => x∈B i

def covered (L : Finset β) (B : β → Finset α) (x : α) : Finset α :=
  (incident L B x).biUnion fun i => (B i).erase x

def leave (V : Finset α) (L : Finset β) (B : β → Finset α) (x : α) : Finset α :=
  V.erase x \ covered L B x

theorem mem_incident {L : Finset β} {B : β → Finset α} {x : α} {i : β} :
    i∈incident L B x ↔ i∈L ∧ x∈B i := Finset.mem_filter

theorem mem_covered {L : Finset β} {B : β → Finset α} {x y : α} :
    y∈covered L B x ↔ y≠x ∧ ∃ i∈L, x∈B i ∧ y∈B i := by
  constructor
  · intro hy
    obtain ⟨i,hi,hyi⟩ := Finset.mem_biUnion.mp hy
    exact ⟨(Finset.mem_erase.mp hyi).1,i,(mem_incident.mp hi).1,
      (mem_incident.mp hi).2,(Finset.mem_erase.mp hyi).2⟩
  · rintro ⟨hne,i,hi,hxi,hyi⟩
    exact Finset.mem_biUnion.mpr ⟨i,mem_incident.mpr ⟨hi,hxi⟩,Finset.mem_erase.mpr ⟨hne,hyi⟩⟩

theorem mem_leave {V : Finset α} {L : Finset β} {B : β → Finset α} {x y : α} :
    y∈leave V L B x ↔ y∈V ∧ y≠x ∧ ¬∃ i∈L,x∈B i ∧ y∈B i := by
  simp only [leave,Finset.mem_sdiff,Finset.mem_erase,mem_covered]
  constructor
  · rintro ⟨⟨hne,hy⟩,hn⟩
    exact ⟨hy,hne,fun h => hn ⟨hne,h⟩⟩
  · rintro ⟨hy,hne,hn⟩
    exact ⟨⟨hne,hy⟩,fun h => hn h.2⟩

theorem leave_symm {V : Finset α} {L : Finset β} {B : β → Finset α}
    {x y : α} (hx : x∈V) (hy : y∈V) :
    y∈leave V L B x ↔ x∈leave V L B y := by
  rw [mem_leave,mem_leave]
  constructor
  · rintro ⟨_,hne,hn⟩
    refine ⟨hx,hne.symm,?_⟩
    rintro ⟨i,hi,hy',hx'⟩
    exact hn ⟨i,hi,hx',hy'⟩
  · rintro ⟨_,hne,hn⟩
    refine ⟨hy,hne.symm,?_⟩
    rintro ⟨i,hi,hx',hy'⟩
    exact hn ⟨i,hi,hy',hx'⟩

theorem links_disjoint {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) (x : α) :
    (incident L B x : Set β).PairwiseDisjoint (fun i => (B i).erase x) := by
  intro i hi j hj hij
  rw [Function.onFun,Finset.disjoint_left]
  intro y hyi hyj
  have hi' := mem_incident.mp (Finset.mem_coe.mp hi)
  have hj' := mem_incident.mp (Finset.mem_coe.mp hj)
  have hyi' := Finset.mem_erase.mp hyi
  have hyj' := Finset.mem_erase.mp hyj
  exact hij (h.unique i hi'.1 j hj'.1 x hi'.2 y hyi'.2 hj'.2 hyj'.2 hyi'.1.symm)

theorem covered_subset {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) (x : α) : covered L B x⊆V.erase x := by
  intro y hy
  obtain ⟨hne,i,hi,_,hyi⟩ := mem_covered.mp hy
  exact Finset.mem_erase.mpr ⟨hne,h.inside i hi hyi⟩

/-- Exact local deficiency, not a bound on the average number of lines. -/
theorem vertex_identity {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) {x : α} (hx : x∈V) :
    (leave V L B x).card + (∑ i∈incident L B x,((B i).card-1))=V.card-1 := by
  have hsum : (covered L B x).card = ∑ i∈incident L B x,((B i).card-1) := by
    unfold covered
    rw [Finset.card_biUnion (links_disjoint h x)]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.card_erase_of_mem (mem_incident.mp hi).2
  have hc := Finset.card_sdiff_add_card_eq_card (covered_subset h x)
  change (leave V L B x).card+(covered L B x).card=(V.erase x).card at hc
  rw [hsum,Finset.card_erase_of_mem hx] at hc
  exact hc

theorem point_slots {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) (k : ℕ) (hk : ∀ i∈L,k≤(B i).card)
    {x : α} (hx : x∈V) :
    (incident L B x).card*(k-1)≤V.card-1 := by
  have hsum : (incident L B x).card*(k-1)≤∑ i∈incident L B x,((B i).card-1) := by
    calc
      _ = ∑ _i∈incident L B x,(k-1) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => by have := hk i (mem_incident.mp hi).1; omega)
  have he := vertex_identity h hx
  omega

/-- Weighted incidence exchange keeps the block-size and vertex
inventories attached to the same finite packing. -/
theorem incidence_exchange {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) (f : β → ℕ) :
    (∑ x∈V,∑ i∈incident L B x,f i)=∑ i∈L,(B i).card*f i := by
  classical
  calc
    _ = ∑ x∈V,∑ i∈L,if x∈B i then f i else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [incident,Finset.sum_filter]
    _ = ∑ i∈L,∑ x∈V,if x∈B i then f i else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have he : V.filter (fun x => x∈B i)=B i := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun hx => hx.2,fun hx => ⟨h.inside i hi hx,hx⟩⟩
      rw [← Finset.sum_filter,he]
      simp [nsmul_eq_mul]

/-- Exact ordered-pair defect identity, including all rich-line excess. -/
theorem global_identity {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) :
    (∑ x∈V,(leave V L B x).card)+(∑ i∈L,(B i).card*((B i).card-1)) =
      V.card*(V.card-1) := by
  rw [← incidence_exchange h (fun i => (B i).card-1),← Finset.sum_add_distrib]
  calc
    _ = ∑ _x∈V,(V.card-1) := Finset.sum_congr rfl (fun x hx => vertex_identity h hx)
    _ = _ := by simp [nsmul_eq_mul]

/-- Local congruence-sensitive strengthening of the global pair count. -/
theorem floor_incidence_bound {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) (k : ℕ) (hk2 : 2≤k) (hk : ∀ i∈L,k≤(B i).card) :
    L.card*k ≤ V.card*((V.card-1)/(k-1)) := by
  have hlow : L.card*k≤∑ i∈L,(B i).card := by
    calc
      _ = ∑ _i∈L,k := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hk
  have hi := incidence_exchange h (fun _ => 1)
  simp [nsmul_eq_mul] at hi
  have hhigh : (∑ x∈V,(incident L B x).card)≤V.card*((V.card-1)/(k-1)) := by
    calc
      _ ≤ ∑ _x∈V,(V.card-1)/(k-1) := by
        apply Finset.sum_le_sum
        intro x hx
        exact (Nat.le_div_iff_mul_le (by omega : 0<k-1)).mpr (point_slots h k hk hx)
      _ = _ := by simp [nsmul_eq_mul]
  omega

/-- Blocks meeting an anchor and an outside point. -/
def crossing (L : Finset β) (B : β → Finset α) (a : β) (x : α) : Finset β :=
  (incident L B x).filter fun i => (B i ∩ B a).Nonempty

def outsideLink (B : β → Finset α) (a : β) (x : α) (i : β) : Finset α :=
  (B i \ B a).erase x

def crossLeave (L : Finset β) (B : β → Finset α) (a : β) (x : α) : Finset α :=
  B a \ covered L B x

private theorem cross_spec {L : Finset β} {B : β → Finset α} {a i : β} {x : α}
    (hi : i∈crossing L B a x) :
    i∈L ∧ x∈B i ∧ (B i∩B a).Nonempty := by
  obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
  exact ⟨(mem_incident.mp hi).1,(mem_incident.mp hi).2,hn⟩

theorem crossing_intersection_one {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) {a i : β} (ha : a∈L) {x : α}
    (hx : x∉B a) (hi : i∈crossing L B a x) :
    (B i∩B a).card=1 := by
  obtain ⟨hiL,hxi,hn⟩ := cross_spec hi
  have hne : i≠a := fun e => hx (e ▸ hxi)
  have hle : (B i∩B a).card≤1 := Finset.card_le_one.mpr (by
    intro y hy z hz
    by_contra hyz
    obtain ⟨hyi,hya⟩ := Finset.mem_inter.mp hy
    obtain ⟨hzi,hza⟩ := Finset.mem_inter.mp hz
    exact hne (h.unique i hiL a ha y hyi z hzi hya hza hyz))
  have hpos := Finset.card_pos.mpr hn
  omega

theorem cross_covered_count {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) {a : β} (ha : a∈L) {x : α} (hx : x∉B a) :
    (B a∩covered L B x).card=(crossing L B a x).card := by
  classical
  let T := crossing L B a x
  have he : T.biUnion (fun i => B i∩B a)=B a∩covered L B x := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,hyi⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hiL,hxi,_⟩ := cross_spec hi
      obtain ⟨hyB,hyA⟩ := Finset.mem_inter.mp hyi
      have hne : y≠x := fun e => hx (e ▸ hyA)
      exact Finset.mem_inter.mpr ⟨hyA,mem_covered.mpr ⟨hne,i,hiL,hxi,hyB⟩⟩
    · intro hy
      obtain ⟨hyA,hc⟩ := Finset.mem_inter.mp hy
      obtain ⟨_,i,hi,hxi,hyi⟩ := mem_covered.mp hc
      have hyi' := Finset.mem_inter.mpr ⟨hyi,hyA⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr
        ⟨mem_incident.mpr ⟨hi,hxi⟩,⟨y,hyi'⟩⟩,hyi'⟩
  have hd : (T : Set β).PairwiseDisjoint (fun i => B i∩B a) := by
    intro i hi j hj hij
    rw [Function.onFun,Finset.disjoint_left]
    intro y hyi hyj
    obtain ⟨hiL,hxi,_⟩ := cross_spec (Finset.mem_coe.mp hi)
    obtain ⟨hjL,hxj,_⟩ := cross_spec (Finset.mem_coe.mp hj)
    obtain ⟨hyi',hya⟩ := Finset.mem_inter.mp hyi
    have hyj' := (Finset.mem_inter.mp hyj).1
    exact hij (h.unique i hiL j hjL x hxi y hyi' hxj hyj'
      (fun e => hx (e.symm ▸ hya)))
  rw [← he,Finset.card_biUnion hd]
  change (∑ i∈T,(B i∩B a).card)=T.card
  calc
    _ = ∑ _i∈T,1 := Finset.sum_congr rfl
      (fun i hi => crossing_intersection_one h ha hx hi)
    _ = _ := by simp

/-- An outside point pays at least k-2 other outside vertices per rich
line meeting the anchor. These payments are disjoint. -/
theorem anchor_crossing_slots {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) (k : ℕ) (hk : ∀ i∈L,k≤(B i).card)
    {a : β} (ha : a∈L) {x : α} (hx : x∈V\B a) :
    (crossing L B a x).card*(k-2)≤(V\B a).card-1 := by
  classical
  let T := crossing L B a x
  have hx' := Finset.mem_sdiff.mp hx
  have hdisj : (T : Set β).PairwiseDisjoint (outsideLink B a x) := by
    intro i hi j hj hij
    rw [Function.onFun,Finset.disjoint_left]
    intro y hyi hyj
    have hi' := cross_spec (Finset.mem_coe.mp hi)
    have hj' := cross_spec (Finset.mem_coe.mp hj)
    have hyi' := Finset.mem_erase.mp hyi
    have hyj' := Finset.mem_erase.mp hyj
    exact hij (h.unique i hi'.1 j hj'.1 x hi'.2.1 y
      (Finset.mem_sdiff.mp hyi'.2).1 hj'.2.1
      (Finset.mem_sdiff.mp hyj'.2).1 hyi'.1.symm)
  have hsub : T.biUnion (outsideLink B a x)⊆(V\B a).erase x := by
    intro y hy
    obtain ⟨i,hi,hyi⟩ := Finset.mem_biUnion.mp hy
    have hi' := cross_spec hi
    obtain ⟨hne,hy'⟩ := Finset.mem_erase.mp hyi
    obtain ⟨hyB,hyA⟩ := Finset.mem_sdiff.mp hy'
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_sdiff.mpr ⟨h.inside i hi'.1 hyB,hyA⟩⟩
  have hsize (i : β) (hi : i∈T) : k-2≤(outsideLink B a x i).card := by
    obtain ⟨hiL,hxi,_⟩ := cross_spec hi
    have hone := crossing_intersection_one h ha hx'.2 hi
    have hsub' : B i∩B a⊆B i := Finset.inter_subset_left
    have hc := Finset.card_sdiff_add_card_eq_card hsub'
    have he : B i\(B i∩B a)=B i\B a := by
      ext y
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    rw [he,hone] at hc
    have hxmem : x∈B i\B a := Finset.mem_sdiff.mpr ⟨hxi,hx'.2⟩
    have hcard := Finset.card_erase_of_mem hxmem
    have hki := hk i hiL
    change k-2≤((B i\B a).erase x).card
    omega
  calc
    _ = ∑ _i∈T,(k-2) := by simp [T,nsmul_eq_mul]
    _ ≤ ∑ i∈T,(outsideLink B a x i).card := Finset.sum_le_sum hsize
    _ = (T.biUnion (outsideLink B a x)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((V\B a).erase x).card := Finset.card_le_card hsub
    _ = _ := Finset.card_erase_of_mem hx

/-- Each external point has at least this many uncovered pairs to a
large anchor block. This can be positive on a linear fraction of V. -/
theorem anchor_cross_leave {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) (k : ℕ) (hk3 : 3≤k) (hk : ∀ i∈L,k≤(B i).card)
    {a : β} (ha : a∈L) {x : α} (hx : x∈V\B a) :
    (B a).card-((V\B a).card-1)/(k-2)≤(crossLeave L B a x).card := by
  have hc := anchor_crossing_slots h k hk ha hx
  have hd := (Nat.le_div_iff_mul_le (by omega : 0<k-2)).mpr hc
  have hcross := cross_covered_count h ha (Finset.mem_sdiff.mp hx).2
  have hs : B a∩covered L B x⊆B a := Finset.inter_subset_left
  have hcard := Finset.card_sdiff_add_card_eq_card hs
  have he : B a\(B a∩covered L B x)=crossLeave L B a x := by
    ext y
    simp only [crossLeave,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [he,hcross] at hcard
  omega

/-- Crossing loss is available as an actual sum over external points,
not a numerical maximum taken on a different configuration. -/
theorem anchor_cut_budget {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) (k : ℕ) (hk3 : 3≤k) (hk : ∀ i∈L,k≤(B i).card)
    {a : β} (ha : a∈L) :
    (V\B a).card*((B a).card-((V\B a).card-1)/(k-2))≤
      ∑ x∈V\B a,(crossLeave L B a x).card := by
  calc
    _ = ∑ _x∈V\B a,((B a).card-((V\B a).card-1)/(k-2)) := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun x hx => anchor_cross_leave h k hk3 hk ha hx)

/-- Global directed leave pays twice for every uncovered cross-pair. -/
theorem cross_leave_twice {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) {a : β} (ha : a∈L) :
    2*(∑ x∈V\B a,(crossLeave L B a x).card)≤∑ x∈V,(leave V L B x).card := by
  classical
  let X := V\B a
  let Y := B a
  have hY : Y⊆V := h.inside a ha
  have hX : X⊆V := Finset.sdiff_subset
  have hdisj (x : α) (hx : x∈X) (y : α) (hy : y∈Y) : y≠x :=
    fun he => (Finset.mem_sdiff.mp hx).2 (he ▸ hy)
  have hf (x : α) (hx : x∈X) : crossLeave L B a x=Y.filter (fun y => y∈leave V L B x) := by
    ext y
    simp only [crossLeave,Finset.mem_sdiff,Finset.mem_filter,mem_leave,mem_covered]
    constructor
    · rintro ⟨hy,hn⟩
      have hne := hdisj x hx y hy
      exact ⟨hy,hY hy,hne,fun he => hn ⟨hne,he⟩⟩
    · rintro ⟨hy,_,_,hn⟩
      exact ⟨hy,fun he => hn he.2⟩
  have hswap : (∑ x∈X,(crossLeave L B a x).card)=
      ∑ y∈Y,(X.filter (fun x => x∈leave V L B y)).card := by
    calc
      _ = ∑ x∈X,∑ y∈Y,if y∈leave V L B x then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hf x hx,← Finset.sum_filter]
        simp
      _ = ∑ y∈Y,∑ x∈X,if y∈leave V L B x then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y hy
        have he : ∀ x∈X,(if y∈leave V L B x then (1:ℕ) else 0)=
            if x∈leave V L B y then 1 else 0 := by
          intro x hx
          by_cases hmem : y∈leave V L B x
          · have hmem' := (leave_symm (hX hx) (hY hy)).mp hmem
            simp [hmem,hmem']
          · have hmem' : x∉leave V L B y := fun h' => hmem ((leave_symm (hX hx) (hY hy)).mpr h')
            simp [hmem,hmem']
        rw [Finset.sum_congr rfl he,← Finset.sum_filter]
        simp
  have hout : (∑ x∈X,(crossLeave L B a x).card)≤∑ x∈X,(leave V L B x).card := by
    apply Finset.sum_le_sum
    intro x hx
    rw [hf x hx]
    apply Finset.card_le_card
    intro y hy
    exact (Finset.mem_filter.mp hy).2
  have hin : (∑ x∈X,(crossLeave L B a x).card)≤∑ y∈Y,(leave V L B y).card := by
    rw [hswap]
    apply Finset.sum_le_sum
    intro y _
    apply Finset.card_le_card
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have he := Finset.sum_sdiff (f:=fun x => (leave V L B x).card) hY
  change (∑ x∈X,(leave V L B x).card)+(∑ x∈Y,(leave V L B x).card)=
    ∑ x∈V,(leave V L B x).card at he
  change 2*(∑ x∈X,(crossLeave L B a x).card)≤_
  omega

/-- Main finite certificate. It retains both the exact cost of a large
anchor and its forced uncovered cross-pair penalty. -/
theorem anchored_pair_defect {V : Finset α} {L : Finset β} {B : β → Finset α}
    (h : LinearPacking V L B) (k : ℕ) (hk3 : 3≤k) (hk : ∀ i∈L,k≤(B i).card)
    {a : β} (ha : a∈L) :
    (L.card-1)*(k*(k-1)) + (B a).card*((B a).card-1) +
      2*((V\B a).card*((B a).card-((V\B a).card-1)/(k-2))) ≤
      V.card*(V.card-1) := by
  have h1 := anchor_cut_budget h k hk3 hk ha
  have h2 := cross_leave_twice h ha
  have hg := global_identity h
  have hl : (L.erase a).card*(k*(k-1)) ≤ ∑ i∈L.erase a,(B i).card*((B i).card-1) := by
    calc
      _ = ∑ _i∈L.erase a,k*(k-1) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hm := hk i (Finset.mem_erase.mp hi).2
        exact Nat.mul_le_mul hm (by omega)
  rw [Finset.card_erase_of_mem ha] at hl
  have hs := Finset.sum_erase_add (s:=L) (fun i => (B i).card*((B i).card-1)) ha
  omega

end Erdos669.VertexLink

namespace Erdos669.VertexLink
open scoped EuclideanGeometry

noncomputable def trace (S : Finset ℝ²) (i : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
  S.filter (· ∈ i)

private theorem line_from_pair {L : AffineSubspace ℝ ℝ²} {a b p q : ℝ²}
    (hL : affineSpan ℝ {a,b}=L) (hab : a≠b)
    (hp : p∈L) (hq : q∈L) (hpq : p≠q) :
    affineSpan ℝ {p,q}=L := by
  have hfin : ∀ {x y : ℝ²},x≠y →
      Module.finrank ℝ (affineSpan ℝ {x,y}).direction=1 := by
    intro x y hxy
    rw [direction_affineSpan,vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  refine (AffineSubspace.eq_iff_direction_eq_of_mem
    (left_mem_affineSpan_pair ℝ p q) hp).mpr ?_
  refine Submodule.eq_of_le_of_finrank_eq
    (AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)) ?_
  rw [hfin hpq,← hL,hfin hab]

/-- Bridge to the repository's actual Euclidean line objects. -/
theorem actual_linear (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
    (hdet : ∀ i∈D,∃ p∈S,∃ q∈S,p≠q ∧ affineSpan ℝ {p,q}=i) :
    LinearPacking S D (trace S) := by
  classical
  constructor
  · intro i _ x hx
    exact (Finset.mem_filter.mp hx).1
  · intro i hi j hj x hx y hy hxj hyj hxy
    obtain ⟨p,_,q,_,hpq,he⟩ := hdet i hi
    obtain ⟨p',_,q',_,hpq',he'⟩ := hdet j hj
    have h1 := line_from_pair he hpq (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
    have h2 := line_from_pair he' hpq' (Finset.mem_filter.mp hxj).2 (Finset.mem_filter.mp hyj).2 hxy
    exact h1.symm.trans h2

theorem actual_anchor_pair_defect (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
    (hdet : ∀ i∈D,∃ p∈S,∃ q∈S,p≠q ∧ affineSpan ℝ {p,q}=i)
    (k : ℕ) (hk3 : 3≤k) (hk : ∀ i∈D,k≤(trace S i).card)
    {a : AffineSubspace ℝ ℝ²} (ha : a∈D) :
    (D.card-1)*(k*(k-1)) + (trace S a).card*((trace S a).card-1) +
      2*((S\trace S a).card*((trace S a).card-((S\trace S a).card-1)/(k-2))) ≤
      S.card*(S.card-1) :=
  anchored_pair_defect (actual_linear S D hdet) k hk3 hk ha

private theorem rich_membership (S : Finset ℝ²) (k : ℕ) (i : AffineSubspace ℝ ℝ²) :
    i∈linesWithAtLeastPointsFor k (S : Set ℝ²) ↔
      (∃ p∈(S : Set ℝ²),∃ q∈(S : Set ℝ²),p≠q ∧ affineSpan ℝ {p,q}=i) ∧
      k≤(↑i∩(S : Set ℝ²)).ncard := by
  simp only [linesWithAtLeastPointsFor,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p,hp,q,hq,hpq,rfl⟩,hk⟩
    exact ⟨⟨p,hp,q,hq,hpq,rfl⟩,hk⟩
  · rintro ⟨⟨p,hp,q,hq,hpq,rfl⟩,hk⟩
    exact ⟨⟨p,hp,q,hq,hpq,rfl⟩,hk⟩

private theorem trace_card (S : Finset ℝ²) (i : AffineSubspace ℝ ℝ²) :
    (trace S i).card=(↑i∩(S : Set ℝ²)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [trace,Finset.mem_filter,Set.mem_inter_iff,SetLike.mem_coe]
  exact and_comm

/-- The whole actual at-least-k family from Solution. No selected
subfamily or hypothetical pair system is substituted for it. -/
theorem all_rich_lines_anchor_defect (S : Finset ℝ²) (k : ℕ) (hk3 : 3≤k)
    (a : AffineSubspace ℝ ℝ²) (ha : a∈linesWithAtLeastPointsFor k (S : Set ℝ²)) :
    ((linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard-1)*(k*(k-1)) +
      (trace S a).card*((trace S a).card-1) +
      2*((S\trace S a).card*((trace S a).card-((S\trace S a).card-1)/(k-2))) ≤
      S.card*(S.card-1) := by
  classical
  have hf : (linesWithAtLeastPointsFor k (S : Set ℝ²)).Finite := by
    refine ((S.finite_toSet.prod S.finite_toSet).image
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1,pq.2})).subset ?_
    intro i hi
    obtain ⟨⟨p,hp,q,hq,_,rfl⟩,_⟩ := (rich_membership S k i).mp hi
    exact ⟨(p,q),Set.mk_mem_prod hp hq,rfl⟩
  let D := hf.toFinset
  have hcard : D.card=(linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ hf).symm
  have hdet : ∀ i∈D,∃ p∈S,∃ q∈S,p≠q ∧ affineSpan ℝ {p,q}=i := by
    intro i hi
    have hi' : i∈linesWithAtLeastPointsFor k (S : Set ℝ²) := by simpa only [D,Set.Finite.mem_toFinset] using hi
    obtain ⟨⟨p,hp,q,hq,hpq,he⟩,_⟩ := (rich_membership S k i).mp hi'
    exact ⟨p,Finset.mem_coe.mp hp,q,Finset.mem_coe.mp hq,hpq,he⟩
  have hk : ∀ i∈D,k≤(trace S i).card := by
    intro i hi
    rw [trace_card]
    have hi' : i∈linesWithAtLeastPointsFor k (S : Set ℝ²) := by simpa only [D,Set.Finite.mem_toFinset] using hi
    exact ((rich_membership S k i).mp hi').2
  have hm : a∈D := by simpa only [D,Set.Finite.mem_toFinset] using ha
  have hh := actual_anchor_pair_defect S D hdet k hk3 hk hm
  rw [hcard] at hh
  exact hh

def fixtureBlock (i : Fin 4) : Finset (Fin 8) :=
  if i=0 then {0,1,2,3,4}
  else if i=1 then {0,5,6}
  else if i=2 then {1,5,7}
  else {2,6,7}

theorem fixture_packing : LinearPacking
    (Finset.univ : Finset (Fin 8)) (Finset.univ : Finset (Fin 4)) fixtureBlock := by
  constructor
  · decide
  · decide

/-- Eight points on an anchor plus triangle-side packing attain equality.
The independent checker realizes the same traces over the rationals. -/
theorem fixture_anchor_equality :
    let V : Finset (Fin 8) := Finset.univ
    let D : Finset (Fin 4) := Finset.univ
    let A := fixtureBlock 0
    (D.card-1)*(3*(3-1))+A.card*(A.card-1)+
      2*((V \ A).card*(A.card-((V \ A).card-1)/(3-2)))=V.card*(V.card-1) := by decide

#print axioms mem_covered
#print axioms mem_leave
#print axioms leave_symm
#print axioms links_disjoint
#print axioms vertex_identity
#print axioms point_slots
#print axioms incidence_exchange
#print axioms global_identity
#print axioms floor_incidence_bound
#print axioms crossing_intersection_one
#print axioms cross_covered_count
#print axioms anchor_crossing_slots
#print axioms anchor_cross_leave
#print axioms anchor_cut_budget
#print axioms cross_leave_twice
#print axioms anchored_pair_defect
#print axioms actual_linear
#print axioms actual_anchor_pair_defect
#print axioms all_rich_lines_anchor_defect
#print axioms fixture_packing
#print axioms fixture_anchor_equality

end Erdos669.VertexLink
