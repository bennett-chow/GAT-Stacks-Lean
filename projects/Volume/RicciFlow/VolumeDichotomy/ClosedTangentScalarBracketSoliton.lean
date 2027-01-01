/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketIdentities
import RicciFlow.Geometry.Operator.Gradient.Affine
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized

/-! # The distinguished tangent potential with its source entropy normalization

The potential is literally the actual log density minus the source Nash limit.
The chart soliton and Hamilton identities do not require completeness. The native
complete normalized soliton is obtained only when the actual chart metric is
complete; no completeness of an arbitrary open chart is asserted.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual source Nash limit calibrates a smooth shrinking potential on
an original regular chart, with its Hamilton constant equal to zero. -/
theorem tangent_regular_chart_source_entropy_soliton {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let F (y : V) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t)) - W
    ∃ hF : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ F,
      gradientRicciSoliton g ⟨F,hF⟩ (1/(0-t)) ∧
      hamiltonNormalized g ⟨F,hF⟩ (1/(0-t)) := by
  intro A hI v g F
  let f (y : V) := -Real.log (v (t,y.val)) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
  obtain ⟨hf, hsol⟩ :=
    P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K V ht
  change ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f at hf
  change gradientRicciSoliton g ⟨f,hf⟩ (1/(0-t)) at hsol
  have hF : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ F := hf.sub contMDiff_const
  refine ⟨hF, ?_, ?_⟩
  · have shift : (⟨f,hf⟩ + ContMDiffMap.const (-W) : C^∞⟮𝓡 K.lim.dim, V; ℝ⟯) =
        ⟨F,hF⟩ := by
      ext y
      change f y + -W = f y - W
      ring
    rw [← shift]
    exact gradientRicciSoliton_add_const hsol (-W)
  · intro x
    change metricScalarAt g x + normGradSqFun g F x = (1/(0-t))*F x
    rw [normGradSqFun_sub_const g (hf.mdifferentiableAt (by simp)) W]
    have hn := P.tangent_regular_chart_source_entropy_normalization
      hε hgood hW hb htimes σ hσ K V ht x
    change (0-t)*(metricScalarAt g x + normGradSqFun g f x) = F x at hn
    have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
    rw [one_div, ← div_eq_inv_mul]
    exact (eq_div_iff (sub_pos.mpr neg).ne').mpr (by simpa only [mul_comm] using hn)

/-- Calibrating the potential does not renormalize the actual kernel. The
original distinguished density retains the factor exp(-W), at every original
interior chart point. This identity is valid for every fixed calibration W. -/
theorem original_window_calibrated_potential_density {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (x : K.lim.Carrier) (W : ℝ) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let c := (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-t))
    let F (y : K.lim.Carrier) := -Real.log (v (t,y)) - c - W
    v (t,x) = Real.exp (-W) * Real.exp (-F x-c) := by
  intro A hI v c F
  have hp := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1.2 (t,x) ht
  have heq : -W+(-F x-c) = Real.log (v (t,x)) := by dsimp only [F]; ring
  rw [← Real.exp_add, heq]
  exact (Real.exp_log hp).symm

/-- The actual normalized kernel density written in terms of the calibrated
potential retains precisely exp(-W) and the original parabolic age factor. -/
theorem original_window_calibrated_potential_density_rpow {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (x : K.lim.Carrier) (W : ℝ) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let c := (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-t))
    let F (y : K.lim.Carrier) := -Real.log (v (t,y)) - c - W
    v (t,x) = Real.exp (-W) * (4*Real.pi*(0-t)) ^ (-(Module.finrank ℝ E : ℝ)/2) *
      Real.exp (-F x) := by
  intro A hI v c F
  have hp := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1.2 (t,x) ht
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have hbase := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos) (sub_pos.mpr neg)
  rw [Real.rpow_def_of_pos hbase, ← Real.exp_add, ← Real.exp_add]
  have heq : (-W + Real.log (4*Real.pi*(0-t)) * (-(Module.finrank ℝ E : ℝ)/2)) + -F x =
      Real.log (v (t,x)) := by dsimp only [F,c]; ring
  rw [heq]
  exact (Real.exp_log hp).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
