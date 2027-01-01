/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.Basic

/-!
# The Ricci flow spacetime of a smooth Ricci flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.1,
remark after Definition 9.1: a conventional Ricci flow `(M, (g_t)_{t ∈ J})` is a Ricci flow
spacetime over `J` with `𝓜 = M × J`, `𝔱` the projection to `J` and `∂_𝔱` the unit vector field
of `J`.

Setting: `M` is an `n`-manifold without boundary (model `𝓡 n`, Hausdorff, σ-compact), `J` a
non-degenerate interval, and `g` a smooth Ricci flow on `J` (`RicciFlow.Geometry.IsRicciFlowOn`,
the chart predicate of `RegularChart`). `ofRicciFlow g hJ hJn hg` is the Ricci flow spacetime on
`M × J` whose atlas is the single identity chart `productChart g hJ hg`.

Its derived notions are the classical ones:
- `sliceEDist_ofRicciFlow`: `d_{g_t}((x, t), (y, t)) = d_{g_t}(x, y)`, the length distance of
  `g_t` on `M` (`riemannianEDistOf`);
- `sliceBall_ofRicciFlow`: the ball `B_{g_t}((x, t), A)` is `B_{g_t}(x, A) × {t}`;
- `survivesTo_ofRicciFlow`, `survivalTimes_ofRicciFlow`, `survivalPoint_ofRicciFlow`: every
  point survives until every time of `J`, with `(x, s)(t) = (x, t)`;
- `isProductDomain_ofRicciFlow`: `S × J` is a product domain over `J`;
- `parabolicNbhd_ofRicciFlow`: `P((x, t); A, -T⁻, T⁺) = B_{g_t}(x, A) × ([t - T⁻, t + T⁺] ∩ J)`;
- `isUnscathed_ofRicciFlow_iff`: it is unscathed exactly when the ball is relatively compact in the
  slice (survival is automatic).
-/

open Set Filter Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry

universe u

section ConstantWorldline

variable {X : Type*} {J : Set ℝ}

/-- The curve `r ↦ (x, r)` of constant position, with junk value `(x, s)` outside `J`. -/
private def constantWorldline (x : X) (s : J) (r : ℝ) : X × J :=
  haveI := Classical.propDecidable (r ∈ J)
  if hr : r ∈ J then (x, ⟨r, hr⟩) else (x, s)

private theorem constantWorldline_of_mem (x : X) (s : J) {r : ℝ} (hr : r ∈ J) :
    constantWorldline x s r = (x, ⟨r, hr⟩) := by
  unfold constantWorldline
  split_ifs
  rfl

end ConstantWorldline

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The identity product chart** `M × J → M × J` of a smooth Ricci flow on `J`. -/
def productChart (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) {J : Set ℝ} (hJ : J.OrdConnected)
    (hg : IsRicciFlowOn g J) : SpacetimeChart J (M × J) fun p => (p.2 : ℝ) where
  dim := n
  Carrier := M
  times := J
  ordConnected_times := hJ
  times_subset := subset_rfl
  times_mem_nhdsWithin _ _ := self_mem_nhdsWithin
  metric := g
  isRicciFlowOn := hg
  toFun := id
  isOpenEmbedding := IsOpenEmbedding.id
  time_toFun _ := rfl

variable {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {J : Set ℝ} (hJ : J.OrdConnected)
  (hJn : J.Nontrivial) (hg : IsRicciFlowOn g J)

@[simp] theorem productChart_apply (p : M × J) : productChart g hJ hg p = p :=
  rfl

theorem productChart_compatible : (productChart g hJ hg).Compatible (productChart g hJ hg) :=
  (productChart g hJ hg).compatible_self

/-- **The Ricci flow spacetime of a smooth Ricci flow** (journal remark after Definition 9.1):
`𝓜 = M × J`, `𝔱(x, t) = t`, with the identity chart, whose time vector field is `∂/∂t` and whose
metric on `ker d𝔱` is `g_t`. -/
def ofRicciFlow (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) {J : Set ℝ} (hJ : J.OrdConnected)
    (hJn : J.Nontrivial) (hg : IsRicciFlowOn g J) : RicciFlowSpacetime J (M × J) where
  time p := p.2
  atlas := {productChart g hJ hg}
  exists_mem_range x := ⟨productChart g hJ hg, rfl, x, rfl⟩
  compatible φ hφ ψ hψ := by
    rw [mem_singleton_iff] at hφ hψ
    subst hφ hψ
    exact productChart_compatible hJ hg
  t2Space := inferInstance
  ordConnected := hJ
  nontrivial _ := hJn

@[simp] theorem ofRicciFlow_time (p : M × J) : (ofRicciFlow g hJ hJn hg).time p = p.2 :=
  rfl

theorem ofRicciFlow_atlas : (ofRicciFlow g hJ hJn hg).atlas = {productChart g hJ hg} :=
  rfl

section Distance

/-- A one-chart distance of the product spacetime bounds the distance of `g_t` from above. -/
theorem riemannianEDistOf_le_chartSliceEDist_ofRicciFlow (t : ℝ) (z w : M × J) :
    riemannianEDistOf (g t) z.1 w.1 ≤ (ofRicciFlow g hJ hJn hg).chartSliceEDist t z w := by
  refine le_iInf₂ fun φ hφ => le_iInf fun a => le_iInf fun b => le_iInf fun s =>
    le_iInf fun _ => le_iInf fun ha => le_iInf fun hb => ?_
  obtain rfl : φ = productChart g hJ hg := hφ
  subst ha hb
  exact le_rfl

/-- A chain length in the product spacetime bounds the distance of `g_t` from above. -/
theorem riemannianEDistOf_le_chainEDist_ofRicciFlow (t : ℝ) (l : List (M × J)) :
    ∀ z w : M × J,
      riemannianEDistOf (g t) z.1 w.1 ≤ (ofRicciFlow g hJ hJn hg).chainEDist t z l w := by
  induction l with
  | nil => exact riemannianEDistOf_le_chartSliceEDist_ofRicciFlow hJ hJn hg t
  | cons v l ih =>
    intro z w
    exact (riemannianEDistOf_triangle _ _ v.1 _).trans
      (add_le_add (riemannianEDistOf_le_chartSliceEDist_ofRicciFlow hJ hJn hg t z v) (ih v w))

@[deprecated riemannianEDistOf_le_chartSliceEDist_ofRicciFlow (since := "2026-10-31")]
alias riemannianEDistOf_le_chartSliceEDist := riemannianEDistOf_le_chartSliceEDist_ofRicciFlow

@[deprecated riemannianEDistOf_le_chainEDist_ofRicciFlow (since := "2026-10-31")]
alias riemannianEDistOf_le_chainEDist := riemannianEDistOf_le_chainEDist_ofRicciFlow

/-- **The slice distance of the product spacetime is the distance of `g_t`**:
`d_{g_t}((x, t), (y, t)) = d_{g_t}(x, y)`. -/
theorem sliceEDist_ofRicciFlow (t : J) (x y : M) :
    (ofRicciFlow g hJ hJn hg).sliceEDist t (x, t) (y, t) = riemannianEDistOf (g t) x y := by
  refine le_antisymm ?_
    (le_iInf fun l => riemannianEDistOf_le_chainEDist_ofRicciFlow hJ hJn hg t l (x, t) (y, t))
  exact (ofRicciFlow g hJ hJn hg).sliceEDist_le (φ := productChart g hJ hg) rfl x y t rfl

/-- **The distance ball of the product spacetime**: `B_{g_t}((x, t), A) = B_{g_t}(x, A) × {t}`. -/
theorem sliceBall_ofRicciFlow (x : M) (t : J) (A : ℝ) :
    (ofRicciFlow g hJ hJn hg).sliceBall (x, t) A =
      {z | z.2 = t ∧ riemannianEDistOf (g t) x z.1 < ENNReal.ofReal A} := by
  ext ⟨y, s⟩
  simp only [RicciFlowSpacetime.mem_sliceBall, ofRicciFlow_time, mem_ofPred_eq]
  constructor
  · rintro ⟨hs, hd⟩
    have hs' : s = t := Subtype.ext hs
    subst hs'
    exact ⟨rfl, by rwa [sliceEDist_ofRicciFlow] at hd⟩
  · rintro ⟨rfl, hd⟩
    exact ⟨rfl, by rwa [sliceEDist_ofRicciFlow]⟩

end Distance

section Survival

/-- Curves of constant position are integral curves of `∂_𝔱` on every set of times in `J`. -/
private theorem isWorldlineOn_constantWorldline (x : M) (s : J) {T : Set ℝ} (hT : T ⊆ J) :
    (ofRicciFlow g hJ hJn hg).IsWorldlineOn (constantWorldline x s) T := by
  intro r _
  refine ⟨productChart g hJ hg, rfl, x, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r' hr'
  exact ⟨hT hr', constantWorldline_of_mem x s (hT hr')⟩

/-- **Survival in the product spacetime**: `(x, s)` survives until every `t ∈ J`, with
`(x, s)(t) = (x, t)`. -/
theorem survivesTo_ofRicciFlow (x : M) (s t : J) :
    (ofRicciFlow g hJ hJn hg).SurvivesTo (x, s) t (x, t) := by
  refine ⟨constantWorldline x s, isWorldlineOn_constantWorldline hJ hJn hg x s ?_, ?_, ?_⟩
  · exact hJ.uIcc_subset s.2 t.2
  · exact constantWorldline_of_mem x s s.2
  · exact constantWorldline_of_mem x s t.2

theorem survivalTimes_ofRicciFlow (p : M × J) :
    (ofRicciFlow g hJ hJn hg).survivalTimes p = J := by
  refine Subset.antisymm ((ofRicciFlow g hJ hJn hg).survivalTimes_subset p) fun t ht => ?_
  exact (survivesTo_ofRicciFlow hJ hJn hg p.1 p.2 ⟨t, ht⟩).mem_survivalTimes

theorem survivalPoint_ofRicciFlow (x : M) (s t : J) :
    (ofRicciFlow g hJ hJn hg).survivalPoint (x, s) t = (x, t) :=
  (survivesTo_ofRicciFlow hJ hJn hg x s t).survivalPoint_eq

/-- In the product spacetime, `(x, s)` survives until `t` exactly at `(x, t)`. -/
theorem survivesTo_ofRicciFlow_iff {x : M} {s : J} {t : ℝ} {z : M × J} :
    (ofRicciFlow g hJ hJn hg).SurvivesTo (x, s) t z ↔ z.1 = x ∧ (z.2 : ℝ) = t := by
  constructor
  · intro h
    have ht : t ∈ J := h.mem_interval
    have := (survivesTo_ofRicciFlow hJ hJn hg x s ⟨t, ht⟩).unique h
    subst this
    exact ⟨rfl, rfl⟩
  · rintro ⟨hx, ht⟩
    obtain ⟨z₁, z₂⟩ := z
    simp only at hx ht
    subst hx
    have hz : z₂ = ⟨t, ht ▸ z₂.2⟩ := Subtype.ext ht
    rw [hz]
    exact survivesTo_ofRicciFlow hJ hJn hg z₁ s ⟨t, ht ▸ z₂.2⟩

/-- **Product domains**: `S × J` is a product domain over `J`. -/
theorem isProductDomain_ofRicciFlow (S : Set M) :
    (ofRicciFlow g hJ hJn hg).IsProductDomain (S ×ˢ univ) J := by
  intro t ht p hp
  refine ⟨(survivalTimes_ofRicciFlow hJ hJn hg p).symm ▸ ht, ?_⟩
  rw [show (t : ℝ) = ((⟨t, ht⟩ : J) : ℝ) from rfl,
    survivalPoint_ofRicciFlow hJ hJn hg p.1 p.2 ⟨t, ht⟩]
  exact ⟨hp.1, mem_univ _⟩

end Survival

section Parabolic

/-- **Parabolic neighbourhoods of the product spacetime**:
`P((x, t); A, -T⁻, T⁺) = B_{g_t}(x, A) × ([t - T⁻, t + T⁺] ∩ J)`. -/
theorem parabolicNbhd_ofRicciFlow (x : M) (t : J) (A Tm Tp : ℝ) :
    (ofRicciFlow g hJ hJn hg).parabolicNbhd (x, t) A Tm Tp =
      {z | riemannianEDistOf (g t) x z.1 < ENNReal.ofReal A ∧
        (z.2 : ℝ) ∈ Icc ((t : ℝ) - Tm) (t + Tp)} := by
  ext ⟨y, s⟩
  simp only [RicciFlowSpacetime.mem_parabolicNbhd, sliceBall_ofRicciFlow, ofRicciFlow_time,
    mem_ofPred_eq]
  constructor
  · rintro ⟨⟨y', s'⟩, ⟨hs', hd⟩, t', ht', hsurv⟩
    simp only at hs' hd
    subst hs'
    rw [survivesTo_ofRicciFlow_iff] at hsurv
    obtain ⟨rfl, hst⟩ := hsurv
    exact ⟨hd, hst ▸ ht'⟩
  · rintro ⟨hd, hs⟩
    exact ⟨(y, t), ⟨rfl, hd⟩, s, hs, (survivesTo_ofRicciFlow_iff hJ hJn hg).2 ⟨rfl, rfl⟩⟩

/-- **Unscathed parabolic neighbourhoods of the product spacetime** are those whose ball is
relatively compact in the slice: survival is automatic. -/
theorem isUnscathed_ofRicciFlow_iff (x : M) (t : J) (A Tm Tp : ℝ) :
    (ofRicciFlow g hJ hJn hg).IsUnscathed (x, t) A Tm Tp ↔
      IsCompact (closure (((↑) : (ofRicciFlow g hJ hJn hg).slice t → M × J) ⁻¹'
        (ofRicciFlow g hJ hJn hg).sliceBall (x, t) A)) := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun y _ => ?_⟩⟩
  rw [survivalTimes_ofRicciFlow hJ hJn hg]
  exact inter_subset_right

end Parabolic

end RicciFlow.Geometry

end
