/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketIdentities
import RicciFlow.VolumeDichotomy.ClosedTangentDistinguishedPotentialTransport

/-! # The constant heat source of the actual shrinking potential

On the same original charts and with the same source entropy W, the literal
potential obeys square(τ f) = -n/2-W. This is the constant source appearing in
Bamler III arXiv v2, proof of Thm_limit_from_selfsimilar, eq_nab_square_split.
It avoids assuming that the shrinking potential itself is harmonic.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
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

/-- The actual distinguished potential has the common source entropy as its
constant heat source. The time derivative is in the original physical clock. -/
theorem tangent_regular_chart_age_potential_heat_source {ε : ℕ → ℝ}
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
    (ht : t ∈ interior K.lim.times) (x : V) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let f (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r))
    deriv (fun r => (0-r)*f r x) t -
      laplacian (LeviCivita g) g (fun y => (0-t)*f t y) x =
        -(Module.finrank ℝ E : ℝ)/2 - W := by
  intro A hI v g f
  obtain ⟨hf, _⟩ := P.tangent_regular_chart_gradient_soliton
    hε hgood hb htimes σ hσ K V ht
  change ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (f t) at hf
  have time := P.tangent_regular_chart_distinguished_potential_hasDerivAt
    hε hgood hb htimes σ hσ K V ht x
  change HasDerivAt (fun r => f r x) (normGradSqFun g (f t) x) t at time
  have hd := ((hasDerivAt_id t).const_sub (0 : ℝ)).mul time
  change HasDerivAt (fun r => (0-r)*f r x)
    (-1*f t x+(0-t)*normGradSqFun g (f t) x) t at hd
  have hl := laplacian_const_smul (LeviCivita g) g (0-t)
    (hf.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (hf x)).mdifferentiableAt (by simp))
  change laplacian (LeviCivita g) g (fun y => (0-t)*f t y) x =
    (0-t)*laplacian (LeviCivita g) g (f t) x at hl
  rw [hd.deriv, hl]
  have hn := P.tangent_regular_chart_source_entropy_normalization
    hε hgood hW hb htimes σ hσ K V ht x
  change (0-t)*(metricScalarAt g x + normGradSqFun g (f t) x) = f t x - W at hn
  have tr := P.tangent_regular_chart_scalar_trace hε hgood hb htimes σ hσ K V ht x
  change metricScalarAt g x + laplacian (LeviCivita g) g (f t) x =
    (Module.finrank ℝ E : ℝ)/(2*(0-t)) at tr
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have tr' := (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    (sub_pos.mpr neg).ne')).mp tr
  linear_combination hn - tr'/2

/-- The spatial forcing gradient in the soliton heat commutator vanishes
pointwise, with the actual source W common to all points of this chart. -/
theorem tangent_regular_chart_age_potential_heat_source_gradient {ε : ℕ → ℝ}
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
    (ht : t ∈ interior K.lim.times) (x : V) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let f (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r))
    gradientFun g (fun y => deriv (fun r => (0-r)*f r y) t -
      laplacian (LeviCivita g) g (fun z => (0-t)*f t z) y) x = 0 := by
  intro A hI v g f
  have heq : (fun y => deriv (fun r => (0-r)*f r y) t -
      laplacian (LeviCivita g) g (fun z => (0-t)*f t z) y) =
        (fun _ => -(Module.finrank ℝ E : ℝ)/2 - W) := by
    funext y
    exact P.tangent_regular_chart_age_potential_heat_source hε hgood hW hb htimes σ hσ K V ht y
  rw [heq, gradientFun_const]

/-- Adding the actual common source constant times physical time gives an
actual caloric potential. This supplies the heat-equation input for native
mixed gradient evolution, without treating f as a harmonic spatial height. -/
theorem tangent_regular_chart_age_potential_caloric {ε : ℕ → ℝ}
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
    (ht : t ∈ interior K.lim.times) (x : V) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let f (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r))
    let H (r : ℝ) (y : V) := ((Module.finrank ℝ E : ℝ)/2+W)*r + (0-r)*f r y
    HasDerivAt (fun r => H r x) (laplacian (LeviCivita g) g (H t) x) t := by
  intro A hI v g f H
  obtain ⟨hf, _⟩ := P.tangent_regular_chart_gradient_soliton
    hε hgood hb htimes σ hσ K V ht
  change ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (f t) at hf
  have time := P.tangent_regular_chart_distinguished_potential_hasDerivAt
    hε hgood hb htimes σ hσ K V ht x
  change HasDerivAt (fun r => f r x) (normGradSqFun g (f t) x) t at time
  have hd := ((hasDerivAt_id t).const_sub (0 : ℝ)).mul time
  change HasDerivAt (fun r => (0-r)*f r x)
    (-1*f t x+(0-t)*normGradSqFun g (f t) x) t at hd
  have hdH := ((hasDerivAt_id t).const_mul ((Module.finrank ℝ E : ℝ)/2+W)).add hd
  have smooth : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (fun y => (0-t)*f t y) :=
    contMDiff_const.mul hf
  have hl := laplacian_add_const (LeviCivita g) g (((Module.finrank ℝ E : ℝ)/2+W)*t)
    (Eventually.of_forall (smooth.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g (smooth x)).mdifferentiableAt (by simp))
  apply hdH.congr_deriv
  change _ = laplacian (LeviCivita g) g
    (fun y => ((Module.finrank ℝ E : ℝ)/2+W)*t+(0-t)*f t y) x
  rw [hl]
  have source := P.tangent_regular_chart_age_potential_heat_source
    hε hgood hW hb htimes σ hσ K V ht x
  change deriv (fun r => (0-r)*f r x) t -
    laplacian (LeviCivita g) g (fun y => (0-t)*f t y) x =
      -(Module.finrank ℝ E : ℝ)/2-W at source
  rw [hd.deriv] at source
  linear_combination source

/-- Joint smoothness of the actual caloric potential on the whole open
comparison slab, supplying the regularity used by mixed heat-gradient evolution. -/
theorem original_window_age_potential_joint_smooth {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) (W : ℝ) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let f (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r))
    let H (r : ℝ) (y : V) := ((Module.finrank ℝ E : ℝ)/2+W)*r+(0-r)*f r y
    ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × V => H z.1 z.2) {z | z.1 ∈ interior K.lim.times} := by
  intro A hI v f H
  have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1
  have hk : ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × V => v (z.1,z.2.val)) {z | z.1 ∈ interior K.lim.times} :=
    pos.1.comp (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn (fun _ hz => hz)
  have hf : ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × V => f z.1 z.2) {z | z.1 ∈ interior K.lim.times} := by
    intro z hz
    have hlog := (Real.contDiffAt_log.mpr (pos.2 (z.1,z.2.val) hz).ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × V => v (q.1,q.2.val)) (x := z) (hk z hz)
    have neg := ((htimes none).le (K.lim.times_subset (interior_subset hz))).2.trans_le hb
    have hbase := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos) (sub_pos.mpr neg)
    have hage : ContMDiffWithinAt (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞
        (fun q : ℝ × V => 4*Real.pi*(0-q.1)) {q | q.1 ∈ interior K.lim.times} z :=
      contMDiffWithinAt_const.mul (contMDiffWithinAt_const.sub contMDiffWithinAt_fst)
    have hn := (Real.contDiffAt_log.mpr hbase.ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × V => 4*Real.pi*(0-q.1)) (x := z) hage
    exact hlog.neg.sub (contMDiffWithinAt_const.mul hn)
  exact (contMDiffOn_const.mul contMDiff_fst.contMDiffOn).add
    ((contMDiffOn_const.sub contMDiff_fst.contMDiffOn).mul hf)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
