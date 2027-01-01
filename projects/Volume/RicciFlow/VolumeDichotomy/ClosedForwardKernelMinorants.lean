/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardHeatNonnegativeDatum
import RicciFlow.VolumeDichotomy.CanonicalForwardSupersolutionComparison
import RicciFlow.VolumeDichotomy.HeatIntegralCompactMinorants
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierInteriorEquality

/-! # Monotonicity for nonnegative supersolutions along the prescribed kernel -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)] [SigmaCompactSpace N] [ConnectedSpace N]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact initial minorant evolves by the actual forward heat equation
up to the prescribed pole. Its duality identity holds on every later interior
row. Pointwise comparison only requires the supersolution up to b. -/
theorem CandidateCanonicalLimitWitness.closedForward_kernel_minorant
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {Q l a b h : ℝ} (hQ : 0 < Q) (hh : h < Q) (hla : l < a) (hab : a < b) (hbh : b ≤ h)
    {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hrep : ∀ t ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M
      (localSignScaledMetric hn Q hQ t)).withDensity (fun x => ENNReal.ofReal (k t x)) = ν t)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1)
    (v : ℝ → M → ℝ) (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ v t x)
    (hvs : ∀ t ∈ Ioo a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (v t))
    (hvt : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => v s x) t)
    (hvP : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ heatOperator (localSignScaledMetric hn Q hQ) v t x)
    {φ : M → ℝ} (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (hφ : ∀ x, 0 ≤ φ x) (hinit : ∀ x, φ x ≤ v a x) :
    ∃ u : M → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ v b x) ∧
      (b = h → (∫ x, φ x ∂ν a) = u p) ∧
      (b < h → Integrable u (ν b) ∧ (∫ x, φ x ∂ν a) = ∫ x, u x ∂ν b) := by
  have hah := hab.trans_le hbh
  obtain ⟨C, hC, U, hU, hsm, hi, hbd, hheat⟩ :=
    W.closedForward_exists_nonnegative_compact_solution hQ hah hh hs hc hφ
  have hI : Icc a b ⊆ Icc a h := Icc_subset_Icc_right hbh
  have hsI : Ioo a b ⊆ Ioo a h := Ioo_subset_Ioo le_rfl hbh
  have hslice (t : ℝ) (ht : t ∈ Ioo a h) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (U t) :=
    contMDiffOn_univ.mp (hsm.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun y _ => ⟨ht,mem_univ y⟩))
  have hcb : Continuous (U b) := continuousOn_univ.mp
    (hU.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨hab.le,hbh⟩,mem_univ y⟩))
  have hle := canonical_bounded_forward_le_supersolution hn W.source.dimension hQ
    (hbh.trans_lt hh) hab hC.le U v (hU.mono (prod_mono hI subset_rfl)) hv
    (fun t ht => hslice t (hsI ht)) (fun t ht x => (hbd t (hI ht) x).2) hpos hvs
    (fun t ht => hheat t (hsI ht)) hvt hvP (by simpa only [hi] using hinit)
  have hpair := H.bounded_forward_pairing_eq_of_interior_smooth hn W.source.dimension hQ hh hC.le
    hrep hm hla hah U hU hsm hbd hheat
  rw [hi] at hpair
  refine ⟨U b, hcb, fun x => (hbd b ⟨hab.le,hbh⟩ x).1, hle b ⟨hab.le,le_rfl⟩, ?_, ?_⟩
  · rintro rfl
    exact hpair
  · intro hlt
    have hlb := hla.trans hab
    have htrim := H.bounded_forward_pairing_eq_of_interior_smooth hn W.source.dimension hQ hh hC.le
      hrep hm hlb hlt U (hU.mono (prod_mono (Icc_subset_Icc_left hab.le) subset_rfl))
      (hsm.mono (prod_mono (Ioo_subset_Ioo hab.le le_rfl) subset_rfl))
      (fun t ht => hbd t ⟨hab.le.trans ht.1,ht.2⟩)
      (fun t ht => hheat t ⟨hab.trans ht.1,ht.2⟩)
    let : IsFiniteMeasure (ν b) := ⟨(hm b ⟨hlb,hlt⟩).trans_lt ENNReal.one_lt_top⟩
    exact ⟨Integrable.of_bound hcb.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hbd b ⟨hab.le,hbh⟩ x).1]
      exact (hbd b ⟨hab.le,hbh⟩ x).2), hpair.trans htrim.symm⟩

end RicciFlow.VolumeDichotomy
