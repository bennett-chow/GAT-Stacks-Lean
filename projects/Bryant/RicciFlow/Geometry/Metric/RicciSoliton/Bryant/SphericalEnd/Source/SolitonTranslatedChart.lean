/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedLevel
import DifferentialGeometry.Topology.Manifold.ImmersionInterior
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphPartial

/-! # A regular hypersurface generates a smooth open cylinder for every steady time -/
noncomputable section
open Set Manifold Function DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hc : RiemannianMetricComplete (I := I) g) (hs : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hs
variable {E' H' L : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold J ∞ L]
  (i : L → M) (hi : ContMDiff J I ∞ i) (himm : ∀ z, Injective (mfderiv J I i z))
  {c : ℝ} (hlevel : ∀ z, f (i z) = c) (hreg : ∀ z, gradFun g f (i z) ≠ 0)

include hi himm hlevel hreg

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ L] in
private theorem gradient_transverse (z : L) (v : TangentSpace J z) (r : ℝ)
    (hv : mfderiv J I i z v + r • gradFun g f (i z) = 0) : r = 0 ∧ v = 0 := by
  have hfi : (f : M → ℝ) ∘ i = (fun _ => c) := funext hlevel
  have hdf := congrArg (fun h : L → ℝ => mfderiv J 𝓘(ℝ) h z v) hfi
  rw [mfderiv_comp z (f.contMDiff.mdifferentiable (by simp) (i z))
    (hi.mdifferentiable (by simp) z), mfderiv_const] at hdf
  have htan : mfderiv I 𝓘(ℝ) f (i z) (mfderiv J I i z v) = 0 := hdf
  have hh := congrArg (mfderiv I 𝓘(ℝ) f (i z)) hv
  rw [map_add, map_smul, map_zero, htan, zero_add, ← inner_gradFun] at hh
  change r * g.inner (i z) (gradFun g f (i z)) (gradFun g f (i z)) = 0 at hh
  have hr := (mul_eq_zero.mp hh).resolve_right (g.pos _ _ (hreg z)).ne'
  rw [hr, zero_smul, add_zero] at hv
  exact ⟨hr, himm z (hv.trans (map_zero _).symm)⟩

/-- Each translated map from the whole hypersurface cylinder is locally a
diffeomorphism; regularity and immersion are needed only on the original level. -/
theorem isLocalDiffeomorph_translated_level
    (hdim : 1 + Module.finrank ℝ E' = Module.finrank ℝ E) {d : ℝ} (hd : 0 < d) :
    IsLocalDiffeomorph (𝓘(ℝ).prod J) I ∞ (fun q : ℝ × L => Φ (q.1 / d) (i q.2)) := by
  let ψ := fun q : ℝ × L => Φ (q.1 / d) (i q.2)
  have hτ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => t / d) := (contDiff_id.div_const d).contMDiff
  have hψ : ContMDiff (𝓘(ℝ).prod J) I ∞ ψ :=
    (smooth_action g f hc hs).comp ((hτ.comp contMDiff_fst).prodMk (hi.comp contMDiff_snd))
  rintro ⟨s,z⟩
  apply isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv hψ
    (BoundarylessManifold.isInteriorPoint (x := (s,z)))
  · simpa only [Module.finrank_prod, Module.finrank_self] using hdim
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,v⟩ hv
  change mfderiv (𝓘(ℝ).prod J) I
    (fun q : ℝ × L => Φ (q.1 / d) (i q.2)) (s,z) (a,v) = 0 at hv
  erw [mfderiv_translated_level g f hc hs i hi d s z a v] at hv
  rw [← map_gradient g f hc hs (s / d) (i z),
    ← map_smul, ← map_add] at hv
  have hv' := ((Φ (s / d)).mfderivToContinuousLinearEquiv (by simp) (i z)).injective
    (hv.trans (map_zero _).symm)
  obtain ⟨ha, hv₀⟩ := gradient_transverse g f i hi himm hlevel hreg z v (a / d) hv'
  exact Prod.ext ((div_eq_zero_iff.mp ha).resolve_right hd.ne') hv₀

/-- The resulting actual open chart has the entire translated product as its
source. In particular its width is independent of curvature away from the leaf. -/
theorem exists_translated_level_chart [Nonempty L]
    (hdim : 1 + Module.finrank ℝ E' = Module.finrank ℝ E) (hinj : Injective i)
    {d : ℝ} (hd : 0 < d) :
    ∃ ψ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × L) M ∞, ψ.source = univ ∧
      ∀ q, ψ q = Φ (q.1 / d) (i q.2) := by
  let ψ := fun q : ℝ × L => Φ (q.1 / d) (i q.2)
  have hloc := isLocalDiffeomorph_translated_level g f hc hs i hi himm hlevel hreg hdim hd
  have hψ := injective_translated_level g f hc hs i hinj hlevel hreg hd
  exact ⟨partialDiffeomorphOfInjectiveLocalDiffeomorph ψ hloc hψ, rfl, fun _ => rfl⟩

end BryantBlueprint.SteadyTranslation
