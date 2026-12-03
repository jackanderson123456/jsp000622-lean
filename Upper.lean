import Ramsey

namespace SmallCover

variable {α : Type*} [DecidableEq α]
variable {edge : α → α → Bool}

/-- The previously computed twelve-vertex upper bound, on the ambient graph. -/
def CoversTwelve (edge : α → α → Bool) : Prop :=
  ∀ s : Finset α, s.card ≤ 12 → Covers edge s 4

/-- The twenty-vertex upper bound, on the ambient graph. -/
def CoversTwenty (edge : α → α → Bool) : Prop :=
  ∀ s : Finset α, s.card = 20 → Covers edge s 6

section Upper

variable (hsymm : ∀ x y, edge x y = edge y x)
variable (h12 : CoversTwelve edge)
include hsymm h12

theorem seventeen_eighteen_cover_six {s : Finset α}
    (hlo : 17 ≤ s.card) (hhi : s.card ≤ 18) : Covers edge s 6 := by
  obtain ⟨a, ha, hca, hma⟩ := three_of_six hsymm (s := s) (by omega)
  have hra : (s \ a).card = s.card - 3 := by
    rw [Finset.card_sdiff_of_subset ha, hca]
  obtain ⟨b, hb, hcb, hmb⟩ := three_of_six hsymm (s := s \ a) (by omega)
  have hrb : ((s \ a) \ b).card = (s \ a).card - 3 := by
    rw [Finset.card_sdiff_of_subset hb, hcb]
  exact Covers.add_class hma (Covers.add_class hmb (h12 _ (by omega)))

theorem nineteen_cover_six {s : Finset α} (hs : s.card = 19) :
    Covers edge s 6 := by
  obtain ⟨a, ha, hca, hma⟩ := four_of_eighteen hsymm (s := s) (by omega)
  have hra : (s \ a).card = 15 := by
    rw [Finset.card_sdiff_of_subset ha, hs, hca]
  obtain ⟨b, hb, hcb, hmb⟩ := three_of_six hsymm (s := s \ a) (by omega)
  have hrb : ((s \ a) \ b).card = 12 := by
    rw [Finset.card_sdiff_of_subset hb, hra, hcb]
  exact Covers.add_class hma (Covers.add_class hmb (h12 _ (by omega)))

theorem twentyone_to_twentythree_cover_seven {s : Finset α}
    (hlo : 21 ≤ s.card) (hhi : s.card ≤ 23) : Covers edge s 7 := by
  obtain ⟨t, ht, hct, hmt⟩ := four_of_eighteen hsymm (s := s) (by omega)
  apply Covers.add_class hmt
  have hr : (s \ t).card = s.card - 4 := by
    rw [Finset.card_sdiff_of_subset ht, hct]
  by_cases h : (s \ t).card = 19
  · exact nineteen_cover_six hsymm h12 h
  · exact seventeen_eighteen_cover_six hsymm h12 (by omega) (by omega)

theorem twentyfive_to_twentyseven_cover_eight {s : Finset α}
    (hlo : 25 ≤ s.card) (hhi : s.card ≤ 27) : Covers edge s 8 := by
  obtain ⟨t, ht, hct, hmt⟩ := four_of_eighteen hsymm (s := s) (by omega)
  apply Covers.add_class hmt
  have hr : (s \ t).card = s.card - 4 := by
    rw [Finset.card_sdiff_of_subset ht, hct]
  exact twentyone_to_twentythree_cover_seven hsymm h12 (by omega) (by omega)

theorem twentyseven_cover_eight {s : Finset α} (hs : s.card = 27) :
    Covers edge s 8 :=
  twentyfive_to_twentyseven_cover_eight hsymm h12 (by omega) (by omega)

end Upper

theorem twentyfour_cover_seven (hsymm : ∀ x y, edge x y = edge y x)
    (h20 : CoversTwenty edge) {s : Finset α} (hs : s.card = 24) :
    Covers edge s 7 := by
  obtain ⟨t, ht, hct, hmt⟩ := four_of_eighteen hsymm (s := s) (by omega)
  apply Covers.add_class hmt
  apply h20
  rw [Finset.card_sdiff_of_subset ht, hs, hct]

theorem twentyeight_cover_eight (hsymm : ∀ x y, edge x y = edge y x)
    (h20 : CoversTwenty edge) {s : Finset α} (hs : s.card = 28) :
    Covers edge s 8 := by
  obtain ⟨t, ht, hct, hmt⟩ := four_of_eighteen hsymm (s := s) (by omega)
  apply Covers.add_class hmt
  apply twentyfour_cover_seven hsymm h20
  rw [Finset.card_sdiff_of_subset ht, hs, hct]

/-- The upper bound at twenty vertices also gives all four upper bounds from 21 to 24. -/
theorem twentyone_to_twentyfour_cover_seven (hsymm : ∀ x y, edge x y = edge y x)
    (h20 : ∀ s : Finset α, s.card ≤ 20 → Covers edge s 6)
    {s : Finset α} (hlo : 21 ≤ s.card) (hhi : s.card ≤ 24) : Covers edge s 7 := by
  obtain ⟨t, ht, hct, hmt⟩ := four_of_eighteen hsymm (s := s) (by omega)
  apply Covers.add_class hmt
  apply h20
  rw [Finset.card_sdiff_of_subset ht, hct]
  omega

/-- Removing one more homogeneous four-set covers orders 25 through 28. -/
theorem twentyfive_to_twentyeight_cover_eight (hsymm : ∀ x y, edge x y = edge y x)
    (h20 : ∀ s : Finset α, s.card ≤ 20 → Covers edge s 6)
    {s : Finset α} (hlo : 25 ≤ s.card) (hhi : s.card ≤ 28) : Covers edge s 8 := by
  obtain ⟨t, ht, hct, hmt⟩ := four_of_eighteen hsymm (s := s) (by omega)
  apply Covers.add_class hmt
  have hr : (s \ t).card = s.card - 4 := by rw [Finset.card_sdiff_of_subset ht, hct]
  exact twentyone_to_twentyfour_cover_seven hsymm h20 (by omega) (by omega)

end SmallCover
