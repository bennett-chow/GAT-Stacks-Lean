/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredChartBump
import RicciFlow.VolumeDichotomy.TransportScalarJets
import RicciFlow.VolumeDichotomy.KernelCentralMassSelection
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

/-! # Actual closed-ball mass from a transported reference bump

The heat comparison is the closed-manifold Comparison Principle in Chow et
al., *Ricci Flow: Techniques and Applications*, Part II (MSM144),
`tex/chapters/chapter10.tex`, section `notes_and_commentary:lbl3`, following
operator equation `notes_and_commentary:lbl4`. Its actual Lean proof is reused
from `KernelCentralMass`. Local metric length comparison supplies the ball.
-/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D N : Type*} [TopologicalSpace D] [TopologicalSpace N]
  [ChartedSpace E D] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ D]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space D] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A local upper metric bound puts the transported support in the actual
closed source ball. A local cutoff-Laplacian bound then gives at least one-half
of the actual kernel mass there. The cutoff on the closed source is constructed. -/
theorem transported_bump_central_closedBall_mass
    (F : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) D N ∞)
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) D)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) D)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {p : D} (χ : SmoothBumpFunction 𝓘(ℝ, E) p)
    {r ρ L C h : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hL : 0 < L) (hC : 0 ≤ C)
    (hsupp : tsupport χ ⊆ riemannianClosedBallOf R p r)
    (hsource : riemannianClosedBallOf R p ρ ⊆ F.source)
    (U : TopologicalSpace.Opens D) (hsU : tsupport χ ⊆ U) (hUs : (U : Set D) ⊆ F.source)
    (hmetric : ∀ t ∈ Icc 0 h, ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
      (G t).inner x v w = (g t).inner (F x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x w))
    (hLap : ∀ t ∈ Ioo 0 h, ∀ x ∈ tsupport χ,
      |laplacian (LeviCivita (G t)) (G t) χ x| ≤ C)
    (hupper : ∀ x ∈ riemannianClosedBallOf R p ρ, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (g 0).inner (F x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x v) ≤ L ^ 2 * R.inner x v v)
    {K : KernelFunction N} (hK : IsEvolvingHeatKernel g 0 h K)
    (hh : 0 < h) (hsmall : C * h ≤ 1 / 2) :
    1 / 2 ≤ (timeKernel (sliceVolume g) K 0 h (F p)).real
      (riemannianClosedBallOf (g 0) (F p) (L * r)) := by
  let v : ℝ → D → ℝ := fun _ x => χ x
  let u := transportedScalar F v
  have hs : tsupport χ ⊆ F.source := hsU.trans hUs
  have hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (univ ×ˢ univ) :=
    (χ.contMDiff.comp contMDiff_snd).contMDiffOn
  have hz : ∀ t ∈ (univ : Set ℝ), ∀ x, x ∉ tsupport χ → v t x = 0 := by
    intro t _ x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hu := transportedScalar_contMDiffOn F v χ.hasCompactSupport hs hv hz
  have hu0 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u 0) := by
    apply contMDiffOn_univ.mp
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨mem_univ (0 : ℝ),mem_univ x⟩)
  have hconst (t : ℝ) : u t = u 0 := rfl
  have hball : F '' tsupport χ ⊆ riemannianClosedBallOf (g 0) (F p) (L * r) := by
    rintro _ ⟨x,hx,rfl⟩
    have hxsmall := hsupp hx
    have hxρ : riemannianEDistOf R p x < ENNReal.ofReal ρ :=
      hxsmall.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrρ)).mpr hrρ)
    have hb := edistOf_map_le_of_metric_upper_on_ball R (g 0) F p x
      (hr.trans hrρ) hL hsource hupper hxρ
    exact hb.trans (by
      rw [ENNReal.ofReal_mul hL.le]
      exact mul_le_mul' le_rfl hxsmall)
  have hbd (x : N) : u 0 x ≤ 1 := by
    by_cases hx : x ∈ F.target
    · change spatialZeroExtension ⟨F.target,F.open_target⟩ _ 0 x ≤ 1
      rw [spatialZeroExtension_apply _ _ hx]
      exact χ.le_one
    · change spatialZeroExtension ⟨F.target,F.open_target⟩ _ 0 x ≤ 1
      simp [spatialZeroExtension,hx]
  have hout (x : N) (hx : x ∉ riemannianClosedBallOf (g 0) (F p) (L * r)) : u 0 x = 0 :=
    transportedScalar_eq_zero F v hz (mem_univ 0) (fun hm => hx (hball hm))
  have hp : p ∈ F.source := hsource (by
    change riemannianEDistOf R p p ≤ ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact bot_le)
  have hpole : u 0 (F p) = 1 := (transportedScalar_apply F v hp 0).trans χ.eq_one
  have hLapSource : ∀ t ∈ Ioo 0 h, ∀ x,
      -C ≤ sliceLaplacian g t (u 0) x := by
    intro t ht x
    by_cases hx : x ∈ F '' tsupport χ
    · obtain ⟨y,hy,rfl⟩ := hx
      have he := transportedScalar_laplacian F v (G t) (g t) (hs hy) t χ.contMDiffAt
        (eventually_nhds_iff.mpr ⟨U,hmetric t ⟨ht.1.le,ht.2.le⟩,U.isOpen,hsU hy⟩)
      change laplacian (LeviCivita (g t)) (g t) (u t) (F y) =
        laplacian (LeviCivita (G t)) (G t) χ y at he
      rw [hconst t] at he
      change -C ≤ laplacian (LeviCivita (g t)) (g t) (u 0) (F y)
      rw [he]
      exact (abs_le.mp (hLap t ht y hy)).1
    · have he := (transportedScalar_outside_jets F v g χ.hasCompactSupport hs
        (subset_univ (Icc 0 h)) hz ⟨ht.1.le,ht.2.le⟩ hx).2.1
      change laplacian (LeviCivita (g t)) (g t) (u t) x = 0 at he
      rw [hconst t] at he
      change -C ≤ laplacian (LeviCivita (g t)) (g t) (u 0) x
      rw [he]
      linarith
  have hm := central_kernel_mass_lower g hh hK (u 0) hu0 hLapSource
    (riemannianClosedBallOf (g 0) (F p) (L * r)) hbd hout (F p) hpole hh le_rfl
  linarith

end RicciFlow.VolumeDichotomy
