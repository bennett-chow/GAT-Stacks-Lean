import RicciFlow.CheegerNaber2015.ConeExclusion.SardSlice
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Topology.SigmaCompactOpen

/-! Vector-valued Sard on the actual open domain of the slicing coordinates. -/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The regular-value conclusion is local in the source. Points outside the
open set where the map is smooth impose no conditions on the map. -/
theorem ContMDiffOn.ae_surjective_mfderiv_on_fiber {U : Set M} (hU : IsOpen U)
    {f : M → F} (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f U) (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∀ᵐ s ∂μ, ∀ x ∈ U, f x = s → Function.Surjective (mfderiv I 𝓘(ℝ, F) f x) := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  have hV : ContMDiff I 𝓘(ℝ, F) ∞ (f ∘ (Subtype.val : V → M)) :=
    contMDiffOn_univ.mp (hf.comp contMDiff_subtype_val.contMDiffOn (fun x _ => x.property))
  filter_upwards [hV.ae_surjective_mfderiv_on_fiber μ] with s hs x hx hxs
  let y : V := ⟨x, hx⟩
  have h := hs y hxs
  rw [mfderiv_comp y ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := I) (U := V) (n := ∞)).mdifferentiableAt (by simp))] at h
  exact Function.Surjective.of_comp h

