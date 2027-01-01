/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartCapture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupBallGeometry

/-! # Finite compact chart covers of entire original closed-manifold balls -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric
open Metric
open RicciFlow.Geometry
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT

include H hB he in
/-- On any retained strict-past time with regular first limit, finitely many compact
parts of genuine smooth-convergence charts cover the entire original closed ball
of arbitrary fixed radius around the convergent marks. Their original points
are also uniformly close to the bounded part of the steady slice. -/
theorem firstBlowup_finite_chart_cover
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {ρ : ℕ → ℕ} {U J : Set ℝ}
    {C : Correspondence (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U} {ι : Type*}
    (K : ι → ConvergenceChart (B.nativePairs B.rescaled ν ρ) C J)
    (htime : ∀ i, TimewiseTendsto (K i))
    {ns : ℕ → ℕ} (hns : StrictMono ns) (s : Ioc a b) (hs : (s : ℝ) < b)
    (hcover : ∀ x : (Q).flow.Slice s, ∃ i, ∃ h : (s : ℝ) ∈ (K i).lim.times,
      ∃ z, (K i).lim.slice ⟨s,h⟩ z = x)
    (htw : MetricFlowPair.ConvergesWithinOnCompacts
      (fun o => B.nativePairs B.rescaled ν ρ (o.map ns)) (C.reindex (Option.map ns))
      (J ∪ {(s : ℝ)}))
    (hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none)
    (m : ∀ n, (MetricFlowPair.ofConjugateHeatFlowSupport
      (B.measure B.rescaled (ρ (ns n)))).flow.Slice s)
    (m₀ : (Q).flow.Slice s)
    (hm : Tendsto (fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩ (m n)) atTop
      (𝓝 (C.embedding none ⟨s,(hc 0).2⟩ m₀))) {R : ℝ} (hR : 0 ≤ R) :
    let f₀ := C.embedding none ⟨s,(hc 0).2⟩
    let fₙ := fun n => C.embedding (some (ns n)) ⟨s,(hc n).1⟩
    ∃ T : Finset (Σ i, {L : Set (K i).lim.Carrier // IsCompact L}),
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ closedBall (m n) R,
        (∃ w ∈ T, ∃ z ∈ w.2.val, ∃ ht : (s : ℝ) ∈ ((K w.1).chart (ns n)).times,
          ((K w.1).chart (ns n)).slice ⟨s,ht⟩ ((K w.1).toCarrier (ns n) z) = ξ) ∧
        ∃ z ∈ closedBall m₀ (R + 2), dist (fₙ n ξ) (f₀ z) < ε := by
  classical
  intro f₀ fₙ
  let Z := C.Space ⟨s,C.subset_ambient none (hc 0).2⟩
  let W := Σ i, {L : Set (K i).lim.Carrier // IsCompact L}
  let F (n : ℕ) (w : W) : Set Z := {z | ∃ y ∈ w.2.val,
    ∃ ht : (s : ℝ) ∈ ((K w.1).chart (ns n)).times, fₙ n
      (((K w.1).chart (ns n)).slice ⟨s,ht⟩ ((K w.1).toCarrier (ns n) y)) = z}
  let A (n : ℕ) := range (fₙ n)
  let X (n : ℕ) := fₙ n '' closedBall (m n) R
  let L := range f₀
  have hi : Isometry f₀ := C.isometry_embedding none _
  have hj (n : ℕ) : Isometry (fₙ n) := C.isometry_embedding (some (ns n)) _
  let : ProperSpace ((Q).flow.Slice s) := H.firstBlowup_limit_properSpace hdom e he hb q hW hT s
  have heq : L ∩ closedBall (f₀ m₀) ((R + 1) + 1) = f₀ '' closedBall m₀ (R + 2) := by
    ext z
    constructor
    · rintro ⟨⟨v,rfl⟩,hv⟩
      refine ⟨v,mem_closedBall.mpr ?_,rfl⟩
      have hrr := (hi.dist_eq v m₀).symm.le.trans (mem_closedBall.mp hv)
      linarith
    · rintro ⟨v,hv,rfl⟩
      refine ⟨⟨v,rfl⟩,mem_closedBall.mpr ?_⟩
      have hrr := (hi.dist_eq v m₀).le.trans (mem_closedBall.mp hv)
      linarith
  have hK : IsCompact (L ∩ closedBall (f₀ m₀) ((R + 1) + 1)) :=
    heq.symm ▸ (isCompact_closedBall m₀ (R + 2)).image hi.continuous
  have hpre : ∀ᶠ n in atTop, IsPreconnected (X n) ∧ fₙ n (m n) ∈ X n ∧
      X n ⊆ A n ∩ closedBall (f₀ m₀) (R + 1) := by
    filter_upwards [hm.eventually (ball_mem_nhds _ zero_lt_one)] with n hn
    refine ⟨(B.stage_closedBall_preconnected (ρ (ns n)) s hs (m n) R).image _
      (hj n).continuous.continuousOn,⟨m n,mem_closedBall_self hR,rfl⟩,?_⟩
    rintro _ ⟨ξ,hξ,rfl⟩
    refine ⟨⟨ξ,rfl⟩,mem_closedBall.mpr ((dist_triangle _ (fₙ n (m n)) _).trans ?_)⟩
    exact add_le_add (((hj n).dist_eq ξ (m n)).le.trans (mem_closedBall.mp hξ))
      (mem_ball.mp hn).le
  have hloc (z : Z) (hz : z ∈ L ∩ closedBall (f₀ m₀) ((R + 1) + 1)) :
      ∃ w : W, ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧
        ∀ ε > 0, ∀ᶠ n in atTop, A n ∩ V ⊆ F n w ∩ thickening ε L := by
    obtain ⟨x,rfl⟩ := hz.1
    obtain ⟨i,hsK,y,rfl⟩ := hcover x
    obtain ⟨δ,hδ,D,hD,hcap⟩ := H.firstBlowup_chart_capture hB hdom e he hb q hW hT (K i)
      (htime i) hns ⟨s,hsK⟩ hs htw hc y
    refine ⟨⟨i,D,hD⟩,ball _ δ,isOpen_ball,mem_ball_self hδ,?_⟩
    intro ε hε
    filter_upwards [hcap ε hε] with n hn
    rintro _ ⟨⟨ξ,rfl⟩,hξ⟩
    obtain ⟨v,hv,ht,hz,hnear⟩ := hn ξ (mem_ball.mp hξ)
    exact ⟨⟨v,hv,ht,congrArg (fₙ n) hz⟩,
      mem_thickening_iff.mpr ⟨f₀ ((K i).lim.slice ⟨s,hsK⟩ v),⟨_,rfl⟩,hnear⟩⟩
  obtain ⟨T,hT'⟩ := eventually_finite_capture_of_preconnected (F := F)
    (show f₀ m₀ ∈ L from ⟨m₀,rfl⟩) hK hm hpre hloc
  refine ⟨T,?_⟩
  intro ε hε
  filter_upwards [hT' ε hε] with n hn
  intro ξ hξ
  obtain ⟨h₁,h₂⟩ := hn (show fₙ n ξ ∈ X n from ⟨ξ,hξ,rfl⟩)
  obtain ⟨w,hw,y,hy,ht,hh⟩ := mem_iUnion₂.mp h₁
  rw [heq] at h₂
  obtain ⟨_,⟨v,hv,rfl⟩,hd⟩ := mem_thickening_iff.mp h₂
  exact ⟨⟨w,hw,y,hy,ht,(hj n).injective hh⟩,v,hv,hd⟩

end BryantBlueprint.SmoothCylindricalModel
