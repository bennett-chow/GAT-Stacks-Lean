/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRegularShrinkerEquation
import RicciFlow.VolumeDichotomy.ClosedOriginalConvergenceChartDimension
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Scalar soliton identities for the distinguished density of the actual tangent -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On each shrinking chart the actual smooth log density defines a gradient
Ricci soliton with the original, unscaled time parameter. -/
theorem tangent_regular_chart_gradient_soliton {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [SigmaCompactSpace W] {t : ℝ}
    (ht : t ∈ interior K.lim.times) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let g := (K.lim.metric t).restrictOpen W
    let f (y : W) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    ∃ hf : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f,
      gradientRicciSoliton g ⟨f, hf⟩ (1 / (0-t)) := by
  intro R hI v g f
  have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1
  have vs : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (fun y : W => v (t,y.val)) :=
    contMDiffOn_univ.mp (pos.1.comp
      (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn (fun _ _ => ht))
  have fs : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f := fun y =>
    (((Real.contDiffAt_log.2 (pos.2 (t,y.val) ht).ne').comp_contMDiffAt
      (f := fun z : W => v (t,z.val)) (x := y) (vs y)).neg).sub contMDiffAt_const
  refine ⟨fs, fun x v₁ v₂ => ?_⟩
  have eqn := congrArg (fun A => A (vec2 (I := 𝓡 K.lim.dim) v₁ v₂))
    (P.tangent_regular_chart_shrinker_equation hε hgood hb htimes σ hσ K W ht x)
  change (metricRicciAt g x + hessTensorAt g f x) (vec2 v₁ v₂) =
    ((1/(2*(0-t))) • metricTensor0S g x) (vec2 v₁ v₂) at eqn
  simp only [Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
    metricRicciAt_apply_eq_ricciTensor, hessTensorAt_apply, metricTensor0S_apply] at eqn
  rw [show 1 / (0-t) / 2 = 1/(2*(0-t)) by ring]
  exact eqn

/-- The trace of the actual tangent equation has the dimension of the original
closed rows. The Laplacian is the Levi-Civita operator of the restricted metric. -/
theorem tangent_regular_chart_scalar_trace {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [SigmaCompactSpace W] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : W) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let g := (K.lim.metric t).restrictOpen W
    let f (y : W) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    metricScalarAt g x + laplacian (LeviCivita g) g f x =
      (Module.finrank ℝ E : ℝ) / (2*(0-t)) := by
  intro R hI v g f
  obtain ⟨hf,sol⟩ := P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K W ht
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have dim := P.original_window_convergence_chart_dimension htimes σ hσ K (interior_subset ht)
    neg x.val
  have tr := gradientRicciSoliton_trace sol x
  rw [laplacian_levi_eq g hf x]
  refine tr.trans ?_
  rw [finrank_euclideanSpace_fin,dim]
  ring

/-- The Perelman scalar expression is spatially constant on each connected open
chart at a fixed time. The constant is not assumed to equal a Nash entropy. -/
theorem tangent_regular_chart_spatial_entropy_constant {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [SigmaCompactSpace W] [ConnectedSpace W] {t : ℝ}
    (ht : t ∈ interior K.lim.times) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let g := (K.lim.metric t).restrictOpen W
    let f (y : W) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    ∃ C : ℝ, ∀ x : W, (0-t) * (2 * laplacian (LeviCivita g) g f x -
      normGradSqFun g f x + metricScalarAt g x) + f x - (Module.finrank ℝ E : ℝ) = C := by
  intro R hI v g f
  obtain ⟨hf,sol⟩ := P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K W ht
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have hτ : 0-t ≠ 0 := (sub_pos.mpr neg).ne'
  obtain ⟨A,hA⟩ := gradientRicciSoliton_hamilton_constant sol
  refine ⟨-(0-t)*A,fun x => ?_⟩
  have tr := P.tangent_regular_chart_scalar_trace hε hgood hb htimes σ hσ K W ht x
  change metricScalarAt g x + laplacian (LeviCivita g) g f x =
    (Module.finrank ℝ E : ℝ) / (2*(0-t)) at tr
  have ham : metricScalarAt g x + normGradSqFun g f x - (1/(0-t)) * f x = A := hA x
  field_simp [hτ] at ham tr
  linear_combination tr - ham

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
