/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCompactSlope
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsAtlas
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsPrincipal
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasIntrinsic
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationWeights

/-! # The regularized intrinsic joining argument near a whole compact support -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- On a compact subset of the inner branch, the regularized switching
argument has a smooth representative. Its derivative under J agrees with the
actual extended slope on a neighborhood of the entire compact set. -/
theorem exists_signed_joined_argument_near_compact
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) {K Ω : Set M}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (N A α ρ : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (J : ℝ → ℝ) :
    let S := metricScalarAt g
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    let w := fun y => μ y 0
    let b := fun y => μ y 1+μ y 2
    let c := fun y => Real.sqrt ((μ y 2-μ y 1)^2+ε^2)
    let q := fun y => (w y-(N+2*w y)*b y+A*(b y)^2/w y+α*c y)/(S y/2)-(1-ρ)
    (∀ x ∈ Ω, 0 < normGradSqFun g f x ∧ S x ≠ 0 ∧ w x ≠ 0 ∧ μ x 2 < w x) →
    (∀ x ∈ K, b x/w x ≤ 3*δ) →
    ∃ q' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ((q' : M → ℝ) =ᶠ[𝓝ˢ K] q) ∧
      ((fun y => signedJoinedSlope (μ y) (S y/2) N A α ρ δ ε J) =ᶠ[𝓝ˢ K]
        fun y => deriv J (q' y)) := by
  intro S μ w b c q hgeo hratio
  have hsmooth (x : M) (hx : x ∈ Ω) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ q x := by
    obtain ⟨hp,hS,hw,hgap⟩ := hgeo x hx
    have hw' := exterior_intrinsic_top_contMDiffAt g f hdim x hp hgap
    have hb' := exterior_intrinsic_lower_trace_contMDiffAt g f hdim x hp hgap
    have hc := intrinsic_regularized_gap_contMDiffAt g f hdim x hp hgap hε
    have hs := (metricScalar_smooth g).contMDiffAt (x := x)
    exact ((((hw'.sub ((contMDiffAt_const.add (contMDiffAt_const.mul hw')).mul hb')).add
      ((contMDiffAt_const.mul (hb'.pow 2)).div₀ hw' hw)).add (contMDiffAt_const.mul hc)).div₀
      (hs.div₀ contMDiffAt_const (by norm_num : (2:ℝ) ≠ 0))
      (div_ne_zero hS (by norm_num))).sub contMDiffAt_const
  obtain ⟨q',hq⟩ := exists_smooth_scalar_representative_near_compact hK hΩ hKΩ q hsmooth
  refine ⟨q',hq,?_⟩
  have hr : ∀ᶠ y in 𝓝ˢ K, b y/w y < 4*δ := by
    rw [eventually_nhdsSet_iff_forall]
    intro x hx
    obtain ⟨hp,_,hw,hgap⟩ := hgeo x (hKΩ hx)
    have h₁ := (exterior_intrinsic_top_contMDiffAt g f hdim x hp hgap).continuousAt
    have h₂ := (exterior_intrinsic_lower_trace_contMDiffAt g f hdim x hp hgap).continuousAt
    exact (h₂.div h₁ hw).eventually (gt_mem_nhds (by linarith only [hratio x hx,hδ] :
      b x/w x < 4*δ))
  filter_upwards [hr,hq] with y hy hyq
  change (if b y/w y < 4*δ then deriv J (q y) else 0) = deriv J (q' y)
  simp only [hy,ite_true,hyq]

end RicciFlow.VolumeDichotomy
