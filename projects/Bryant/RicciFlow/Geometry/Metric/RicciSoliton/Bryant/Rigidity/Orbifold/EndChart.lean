/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.PositiveMass
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation

/-! # Inverse lifts of the Euclidean end chart and its coordinate density -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- On a centered regular chart the quotient projection is injective. -/
theorem Atlas.injective_project_of_regular (A : Atlas X) (p : X) (hp : A.Regular p) :
    Function.Injective (A.chart p).project := by
  intro u v he
  obtain ⟨γ, hγ, huv⟩ := ((A.chart p).fibers u v).mp he
  have : Subsingleton (A.chart p).group := hp
  have hh := congrArg Subtype.val (Subsingleton.elim (⟨γ, hγ⟩ : (A.chart p).group) 1)
  change γ = 1 at hh
  subst γ
  exact Subtype.ext huv

namespace EuclideanEnd

/-- One smooth lift of the end parametrization on an open coordinate patch. -/
structure Patch (e : EuclideanEnd A) (p : X) where
  lift : PartialDiffeomorph model model V (A.chart p).Domain ∞
  domain : Set V
  open_domain : IsOpen domain
  coord_source : domain ⊆ e.chart.source
  lift_source : domain ⊆ lift.source
  over_base : ∀ y ∈ domain, (A.chart p).project (lift y) = e.chart y

/-- Every point of the end admits a patch centered at its projected point. -/
theorem exists_patch (e : EuclideanEnd A) {y : V} (hy : y ∈ e.chart.source) :
    ∃ P : Patch e (e.chart y), y ∈ P.domain := by
  let p := e.chart y
  let z := (A.chart p).origin
  let π := (A.chart p).project
  let F := e.chart.symm ∘ π
  have hπ : π z = p := A.center p
  have hpy : p ∈ e.chart.target := e.chart.map_source hy
  have hF : IsLocalDiffeomorphAt model model ∞ F z := e.smooth_coordinates p z (by
    change π z ∈ e.chart.target
    rwa [hπ])
  let B := hF.localInverse
  have hFy : F z = y := (congrArg e.chart.symm hπ).trans (e.chart.left_inv hy)
  have hBy : B y = z := hFy ▸ hF.localInverse_left_inv hF.localInverse_mem_target
  have hB : y ∈ B.source := hFy ▸ hF.localInverse_mem_source
  have hcont : ContinuousAt (π ∘ B) y :=
    (A.chart p).continuous_project.continuousAt.comp
      (hFy ▸ hF.contMDiffAt_localInverse.continuousAt)
  have hnt : ∀ᶠ w in 𝓝 y, π (B w) ∈ e.chart.target := hcont.preimage_mem_nhds
    (e.chart.open_target.mem_nhds (show π (B y) ∈ e.chart.target from hBy ▸ hπ ▸ hpy))
  have hn : ∀ᶠ w in 𝓝 y, (w ∈ e.chart.source ∧ w ∈ B.source) ∧ π (B w) ∈ e.chart.target := by
    filter_upwards [e.chart.open_source.mem_nhds hy, B.open_source.mem_nhds hB, hnt] with w h₁ h₂ h₃
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨U, hU, hopen, hyU⟩ := mem_nhds_iff.mp hn
  refine ⟨⟨B, U, hopen, fun w hw => (hU hw).1.1, fun w hw => (hU hw).1.2, ?_⟩, hyU⟩
  intro w hw
  have he : F (B w) = w := hF.localInverse_right_inv (hU hw).1.2
  exact (e.chart.right_inv (hU hw).2).symm.trans (congrArg e.chart he)

/-- The coordinate Riemannian density with respect to the fixed Haar basis. -/
def coordDensity (G : Fin 4 → Fin 4 → V → ℝ) (y : V) : ℝ :=
  let b := chartModelBasis V
  Real.sqrt (Matrix.of fun i j => ∑ a, ∑ d,
    G a d y * inner ℝ (coordinateAxis a) (b i) * inner ℝ (coordinateAxis d) (b j)).det

/-- The density computed using a local lift is the density of the single metric
matrix from the end chart. The chain rule cancels both chart derivatives. -/
theorem Patch.paramDensity_eq {e : EuclideanEnd A} {p : X} (P : Patch e p)
    (g : RiemannianMetric A) {G : Fin 4 → Fin 4 → V → ℝ} (hG : e.Components g G)
    (y : V) (hy : y ∈ P.domain) : paramDensity (g.lift p) P.lift y = coordDensity G y := by
  let π := (A.chart p).project
  let F := e.chart.symm ∘ π
  have ht : π (P.lift y) ∈ e.chart.target := by
    change (A.chart p).project (P.lift y) ∈ e.chart.target
    rw [P.over_base y hy]
    exact e.chart.map_source (P.coord_source hy)
  have hFy (w : V) (hw : w ∈ P.domain) : F (P.lift w) = w :=
    (congrArg e.chart.symm (P.over_base w hw)).trans (e.chart.left_inv (P.coord_source hw))
  have he : F ∘ P.lift =ᶠ[𝓝 y] id := by
    filter_upwards [P.open_domain.mem_nhds hy] with w hw
    exact hFy w hw
  have hD := he.mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp y ((e.smooth_coordinates p _ ht).mdifferentiableAt (by simp))
    (P.lift.mdifferentiableAt (by simp) (P.lift_source hy)), mfderiv_id] at hD
  have hentry (v w : V) :
      (g.lift p).inner (P.lift y) (mfderiv model model P.lift y v)
        (mfderiv model model P.lift y w) =
        ∑ i, ∑ j, G i j y * inner ℝ (coordinateAxis i) v * inner ℝ (coordinateAxis j) w := by
    have h := hG p (P.lift y) ht (mfderiv model model P.lift y v) (mfderiv model model P.lift y w)
    have hd (t : V) : mfderiv model model F (P.lift y) (mfderiv model model P.lift y t) = t :=
      DFunLike.congr_fun hD t
    dsimp only at h
    change _ = ∑ i, ∑ j, G i j (F (P.lift y)) *
      inner ℝ (coordinateAxis i) (mfderiv model model F _ (mfderiv model model P.lift y v)) *
      inner ℝ (coordinateAxis j) (mfderiv model model F _ (mfderiv model model P.lift y w)) at h
    simpa only [hFy y hy, hd] using h
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  exact hentry _ _

end EuclideanEnd
end BryantOrbifold
