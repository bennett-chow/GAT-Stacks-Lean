/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointGluing

/-! # Removing the proper reverse-time anchor -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Geometry.Connection

/-- Assemble all the proper reversed cylinders in the original increasing
time coordinate using uniqueness at each physical time. -/
def nativeAdjointClocksContract (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ∀ a T : ℝ, a < T →
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    ∀ (k : ∀ r, Lp ℝ 2 (μ r)) (C : ℝ → ℝ),
      (∀ c ∈ Ioo a T,
        ∃ f : ℝ → M → ℝ,
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
            (Ioo 0 (c - a) ×ˢ univ) ∧
          ∀ r ∈ Ioo 0 (c - a), ContMDiff I 𝓘(ℝ) ∞ (f r) ∧ f r =ᵐ[μ (c - r)] k (c - r) ∧
            (∀ w : M → ℝ, Continuous w → w =ᵐ[μ (c - r)] k (c - r) → w = f r) ∧
            (∫ x, f r x ∂μ (c - r)) = 1 ∧
            ∀ x, (0 ≤ f r x ∧ f r x ≤ C (c - r)) ∧
              HasDerivAt (fun s => f s x)
                (laplacian (LeviCivita (g (c - r))) (g (c - r)) (f r) x -
                  metricScalarAt (g (c - r)) x * f r x) r) →
      ∃ f : ℝ → M → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
          (Ioo a T ×ˢ univ) ∧
        ∀ r ∈ Ioo a T, ContMDiff I 𝓘(ℝ) ∞ (f r) ∧ f r =ᵐ[μ r] k r ∧
          (∀ w : M → ℝ, Continuous w → w =ᵐ[μ r] k r → w = f r) ∧
          (∫ x, f r x ∂μ r) = 1 ∧
          ∀ x, (0 ≤ f r x ∧ f r x ≤ C r) ∧
            HasDerivAt (fun s => f s x)
              (metricScalarAt (g r) x * f r x - laplacian (LeviCivita (g r)) (g r) (f r) x) r

omit [I.Boundaryless] in
/-- The physical class fixes a continuous function at each time. On each
open subinterval these slices coincide with one reflected smooth lift. -/
theorem native_adjoint_clocks (g : ℝ → SmoothRiemannianMetric I M) :
    nativeAdjointClocksContract g := by
  classical
  intro a T _ μ k C h
  have hl (c : ℝ) (hc : c ∈ Ioo a T) :
      ∃ u : ℝ → M → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => u p.1 p.2)
          (Ioo a c ×ˢ univ) ∧
        ∀ r ∈ Ioo a c, ContMDiff I 𝓘(ℝ) ∞ (u r) ∧ u r =ᵐ[μ r] k r ∧
          (∀ w : M → ℝ, Continuous w → w =ᵐ[μ r] k r → w = u r) ∧
          (∫ x, u r x ∂μ r) = 1 ∧
          ∀ x, (0 ≤ u r x ∧ u r x ≤ C r) ∧
            HasDerivAt (fun s => u s x)
              (metricScalarAt (g r) x * u r x - laplacian (LeviCivita (g r)) (g r) (u r) x) r := by
    obtain ⟨f, hf, he⟩ := h c hc
    have hsub (r : ℝ) (hr : r ∈ Ioo a c) : c - r ∈ Ioo 0 (c - a) :=
      ⟨sub_pos.mpr hr.2, sub_lt_sub_left hr.1 c⟩
    refine ⟨fun r => f (c - r), ?_, ?_⟩
    · have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × M => (c - p.1, p.2)) :=
        (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
      exact hf.comp hm.contMDiffOn (fun _ hp => ⟨hsub _ hp.1, hp.2⟩)
    intro r hr
    have hh := he (c - r) (hsub r hr)
    rw [sub_sub_cancel] at hh
    refine ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, ?_⟩
    intro x
    obtain ⟨hb, hd⟩ := hh.2.2.2.2 x
    refine ⟨hb, ?_⟩
    have ht := hd.comp r ((hasDerivAt_id' r).const_sub c)
    simpa only [Function.comp_def, mul_neg_one, neg_sub] using ht
  have hex (t : ℝ) (ht : t ∈ Ioo a T) :
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ f =ᵐ[μ t] k t := by
    obtain ⟨c, htc, hc⟩ := exists_between ht.2
    obtain ⟨u, _, hu⟩ := hl c ⟨ht.1.trans htc, hc⟩
    exact ⟨u t, (hu t ⟨ht.1, htc⟩).1, (hu t ⟨ht.1, htc⟩).2.1⟩
  choose! f hf he using hex
  have hloc (t : ℝ) (ht : t ∈ Ioo a T) :
      (∀ x, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => f p.1 p.2) (t, x)) ∧
      (∀ w : M → ℝ, Continuous w → w =ᵐ[μ t] k t → w = f t) ∧
      (∫ x, f t x ∂μ t) = 1 ∧
      ∀ x, (0 ≤ f t x ∧ f t x ≤ C t) ∧
        HasDerivAt (fun s => f s x)
          (metricScalarAt (g t) x * f t x - laplacian (LeviCivita (g t)) (g t) (f t) x) t := by
    obtain ⟨c, htc, hc⟩ := exists_between ht.2
    obtain ⟨u, hm, hu⟩ := hl c ⟨ht.1.trans htc, hc⟩
    have hi : Ioo a c ⊆ Ioo a T := Ioo_subset_Ioo le_rfl hc.le
    have eq (r) (hr : r ∈ Ioo a c) : f r = u r :=
      (hu r hr).2.2.1 _ (hf r (hi hr)).continuous (he r (hi hr))
    have ht' : t ∈ Ioo a c := ⟨ht.1, htc⟩
    have hu' := (hu t ht').2.2
    rw [eq t ht']
    refine ⟨?_, hu'.1, hu'.2.1, ?_⟩
    · intro x
      have hmem : (t, x) ∈ Ioo a c ×ˢ (univ : Set M) := ⟨ht', mem_univ _⟩
      have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
          (Ioo a c ×ˢ univ) := hm.congr (fun p hp => congrFun (eq p.1 hp.1) p.2)
      exact hsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
    intro x
    exact ⟨(hu'.2.2 x).1, (hu'.2.2 x).2.congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ht').mono fun r hr => congrFun (eq r hr) x)⟩
  exact ⟨f, (fun p hp => ((hloc p.1 hp.1).1 p.2).contMDiffWithinAt),
    fun t ht => ⟨hf t ht, he t ht, (hloc t ht).2⟩⟩

end DifferentialGeometry.PDE.RicciFlow
end
