/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Variation.EndpointSupport
import RicciFlow.Geometry.Comparison.Variation.EndpointEnergyTrace
import RicciFlow.Geometry.Comparison.Variation.MetricRicci
import RicciFlow.Geometry.Operator.Laplacian.Exponential
import RicciFlow.Geometry.Geodesic.FiniteDistance
import RicciFlow.Geometry.Geodesic.ParallelFrame
import RicciFlow.Analysis.Parabolic.TwoPointComparison
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import RicciFlow.Geometry.Metric.Family.NormalNeighborhood
import RicciFlow.Geometry.Exponential.DistanceCalculus
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalTrace
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bamler's simultaneous squared-distance energy barrier

Bamler2008.07093v3, Thm_HE_dist; EntropyRevision iteration136,
`thm:distance-barrier`, ER-DIST-energy-barrier.

The metric family is represented on a local open smooth extension of time.
Only the super-Ricci inequality at the contact time is needed. The blueprint's
included-endpoint convention is local smooth extendibility. The viscosity
consequence uses full-neighborhood or past-time lower tests; unrestricted
future-side tests at an initial endpoint do not satisfy this conclusion.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
open Exponential Geodesic Variation
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Off the diagonal, the actual squared distance has a smooth local upper support
with Bamler's simultaneous endpoint energy constant. -/
private theorem distance_sq_upper_support_off_diagonal
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hSR : ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x y : M) (hxy : x ≠ y) :
    ∃ (W : Set (ℝ × M × M)) (b : ℝ → M → M → ℝ),
      IsOpen W ∧ (t, x, y) ∈ W ∧ W ⊆ J ×ˢ univ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M × M => b q.1 q.2.1 q.2.2) W ∧
      (∀ q ∈ W, (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 ≤
        b q.1 q.2.1 q.2.2) ∧
      b t x y = (riemannianEDistOf (g t) x y).toReal ^ 2 ∧
      -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) ≤
        twoPointHeatOperator g b t x y := by
  classical
  let L := (riemannianEDistOf (g t) x y).toReal
  obtain ⟨γ, hγ, hgeo, hx, hy, hu, _⟩ :=
    exists_unit_geodesic_of_finite_edist (g t) x y hxy (riemannianEDistOf_ne_top (g t) x y)
  have hyL : γ L = y := hy
  have hL : 0 < L := by
    by_contra hn
    have hz : L = 0 := le_antisymm (le_of_not_gt hn) ENNReal.toReal_nonneg
    have hy' : γ L = y := hy
    rw [hz, hx] at hy'
    exact hxy hy'
  have hgeo' : IsGeodesicOn (g t) γ (Icc 0 L) := hgeo.isGeodesicOn _
  obtain ⟨e, hv, he, _, hp, hON⟩ :=
    exists_smooth_parallel_frame_with_velocity (g t) γ hγ hL hgeo' (fun r _ => hu r)
  have hc : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E := by
    exact Nat.sub_add_cancel (NeZero.pos (Module.finrank ℝ E))
  have hg₀ := RiemannianMetricComplete.of_compact (g t)
  obtain ⟨U, V, b, hU, hV, hxU, hyV, hb, hupper, hcentral, hrayX, hrayY⟩ :=
    exists_endpoint_energy_majorant g hJ hg (g t) hg₀ hL hγ e he hc
      (hON 0 ⟨le_rfl, hL.le⟩) (hON L ⟨hL.le, le_rfl⟩)
  have henergy : curveEnergy (g t) γ 0 L = L := by
    calc
      _ = ∫ _r in (0 : ℝ)..L, (1 : ℝ) := intervalIntegral.integral_congr (fun r _ => hu r)
      _ = L := by simp
  have hcontact : b t (γ 0) (γ L) = L ^ 2 := by rw [hcentral, henergy]; ring
  have hbx : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun z => b t z (γ L)) U :=
    hb.comp (contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)).contMDiffOn
      (fun z hz => ⟨ht, hz, hyV⟩)
  have hby : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun z => b t (γ 0) z) V :=
    hb.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)).contMDiffOn
      (fun z hz => ⟨ht, hxU, hz⟩)
  let A := fun i => deriv (deriv (fun s : ℝ => curveEnergy (g t)
    (fun r => endpointExpVariation (g t) L e (s • Pi.single i 1) 0 r) 0 L)) 0
  let B := fun i => deriv (deriv (fun s : ℝ => curveEnergy (g t)
    (fun r => endpointExpVariation (g t) L e 0 (s • Pi.single i 1) r) 0 L)) 0
  have hdx (i) : deriv (deriv (fun s : ℝ =>
      b t (expMap (g t) (γ 0) (s • e i 0)) (γ L))) 0 = L * A i := by
    have h := (hrayX t i).deriv.deriv_eq
    simpa only [deriv_const_mul_field', deriv_const_mul_field] using h
  have hdy (i) : deriv (deriv (fun s : ℝ =>
      b t (γ 0) (expMap (g t) (γ L) (s • e i L)))) 0 = L * B i := by
    have h := (hrayY t i).deriv.deriv_eq
    simpa only [deriv_const_mul_field', deriv_const_mul_field] using h
  have hlx : laplacian (LeviCivita (g t)) (g t) (fun z => b t z (γ L)) (γ 0) =
      ∑ i, L * A i := by
    rw [laplacian_eq_sum_secondDeriv_expMap (g t) hg₀ hU hbx hxU
      (fun i => e i 0) hc (hON 0 ⟨le_rfl, hL.le⟩)]
    exact Finset.sum_congr rfl (fun i _ => hdx i)
  have hly : laplacian (LeviCivita (g t)) (g t) (fun z => b t (γ 0) z) (γ L) =
      ∑ i, L * B i := by
    rw [laplacian_eq_sum_secondDeriv_expMap (g t) hg₀ hV hby hyV
      (fun i => e i L) hc (hON L ⟨hL.le, le_rfl⟩)]
    exact Finset.sum_congr rfl (fun i _ => hdy i)
  have htrace := sum_secondDeriv_endpointEnergy (g t) hg₀ γ hγ e he hL hgeo'
    hp hON (fun r _ => hv r)
  have hlap : laplacian (LeviCivita (g t)) (g t) (fun z => b t z (γ L)) (γ 0) +
      laplacian (LeviCivita (g t)) (g t) (fun z => b t (γ 0) z) (γ L) =
      4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2 -
        2 * L * ∫ r in (0 : ℝ)..L, ricciTensor (g t) (γ r)
          (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) := by
    rw [hlx, hly, ← Finset.sum_add_distrib]
    have heq : (∑ i, (L * A i + L * B i)) = L * ∑ i, (A i + B i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq]
    exact htrace
  have htime := mul_le_mul_of_nonneg_left
    (deriv_curveEnergy_ge_ricci g hJ hg ht hSR γ hγ hL.le) hL.le
  have hct : (fun s => b s (γ 0) (γ L)) =
      (fun s => L * curveEnergy (g s) γ 0 L) := funext hcentral
  have hbound : -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) ≤
      twoPointHeatOperator g b t (γ 0) (γ L) := by
    unfold twoPointHeatOperator
    rw [hct, deriv_const_mul_field]
    linarith
  refine ⟨J ×ˢ (U ×ˢ V), b, hJ.prod (hU.prod hV), ?_,
    (fun q hq => ⟨hq.1, mem_univ _⟩), hb, ?_, ?_, ?_⟩
  · exact ⟨ht, hx ▸ hxU, hy ▸ hyV⟩
  · intro q hq
    exact hupper q.1 q.2.1 hq.2.1 q.2.2 hq.2.2
  · change b t x y = L ^ 2
    simpa only [hx, hyL] using hcontact
  · simpa only [hx, hyL] using hbound

omit [PreconnectedSpace M] in
/-- At the diagonal the actual squared distance is smooth and is its own upper support. -/
private theorem distance_sq_upper_support_diagonal
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) (x : M) :
    ∃ (W : Set (ℝ × M × M)) (b : ℝ → M → M → ℝ),
      IsOpen W ∧ (t, x, x) ∈ W ∧ W ⊆ J ×ˢ univ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M × M => b q.1 q.2.1 q.2.2) W ∧
      (∀ q ∈ W, (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 ≤
        b q.1 q.2.1 q.2.2) ∧
      b t x x = (riemannianEDistOf (g t) x x).toReal ^ 2 ∧
      -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) ≤
        twoPointHeatOperator g b t x x := by
  classical
  have hCJ : ({(t, x)} : Set (ℝ × M)) ⊆ J ×ˢ univ := by
    rintro q hq
    rcases mem_singleton_iff.mp hq with rfl
    exact ⟨ht, mem_univ _⟩
  obtain ⟨V, _, hCV, hVJ, r, hr, Φ, hsrc, htgt, _, _, hd, hsm, hF⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ
      (fun s _ => RiemannianMetricComplete.of_compact (g s)) hg
      isCompact_singleton hCJ (D := univ) isOpen_univ (fun _ _ => mem_univ _)
  have hbase : (t, x) ∈ V := hCV (mem_singleton _)
  have hz : (t, (⟨x, (0 : E)⟩ : TangentBundle I M)) ∈ Φ.source := by
    rw [hsrc]
    refine ⟨hbase, ?_⟩
    change Real.sqrt ((g t).inner x (0 : TangentSpace I x) (0 : TangentSpace I x)) < r
    simpa only [map_zero, Real.sqrt_zero] using hr
  have hpoint : (t, x, x) ∈ Φ.target := by
    have h := Φ.map_source hz
    rw [hF] at h
    change (t, x, expMap (g t) x (0 : TangentSpace I x)) ∈ Φ.target at h
    rw [expMap_zero] at h
    exact h
  have hsub : Φ.target ⊆ J ×ˢ univ := by
    intro q hq
    rw [htgt] at hq
    exact ⟨(hVJ hq.1).1, mem_univ _⟩
  have hh := (distance_sq_gradient_hessian_of_expMap_parameter_graph g t x
    (RiemannianMetricComplete.of_compact (g t)) Φ hF hd hz).2
  let S := {y : M | (t, x, y) ∈ Φ.target}
  have hS : IsOpen S := Φ.open_target.preimage
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hxS : x ∈ S := hpoint
  have hsf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => (riemannianEDistOf (g t) x y).toReal ^ 2) S :=
    hsm.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)).contMDiffOn
      (fun _ hy => hy)
  obtain ⟨B, hON⟩ := Tensor0SBundle.exists_orthonormal_basis (g t) x
  have hly : laplacian (LeviCivita (g t)) (g t)
      (fun y => (riemannianEDistOf (g t) x y).toReal ^ 2) x =
      2 * (Module.finrank ℝ E : ℝ) := by
    rw [laplacian_eq_sum_hessFun_of_contMDiffOn (g t) hS hsf hxS B hON]
    simp only [hh, hON, ite_true, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change (Module.finrank ℝ E : ℝ) * 2 = 2 * (Module.finrank ℝ E : ℝ)
    ring
  have heq : (fun y => (riemannianEDistOf (g t) y x).toReal ^ 2) =
      (fun y => (riemannianEDistOf (g t) x y).toReal ^ 2) := by
    funext y
    rw [riemannianEDistOf_comm]
  have hlx : laplacian (LeviCivita (g t)) (g t)
      (fun y => (riemannianEDistOf (g t) y x).toReal ^ 2) x =
      2 * (Module.finrank ℝ E : ℝ) := by rw [heq]; exact hly
  let b := fun s p q => (riemannianEDistOf (g s) p q).toReal ^ 2
  have htime : deriv (fun s => b s x x) t = 0 := by
    simp only [b, riemannianEDistOf_self, ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0),
      deriv_const]
  have hop : twoPointHeatOperator g b t x x = -4 * (Module.finrank ℝ E : ℝ) := by
    unfold twoPointHeatOperator
    rw [htime]
    change 0 - laplacian (LeviCivita (g t)) (g t)
      (fun y => (riemannianEDistOf (g t) y x).toReal ^ 2) x -
      laplacian (LeviCivita (g t)) (g t)
      (fun y => (riemannianEDistOf (g t) x y).toReal ^ 2) x = _
    rw [hlx, hly]
    ring
  have hn : (Module.finrank ℝ E : ℝ) = (Module.finrank ℝ E - 1 : ℕ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel (NeZero.pos (Module.finrank ℝ E))).symm
  have hpi : 8 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hmul := mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E - 1) :
    (0 : ℝ) ≤ (Module.finrank ℝ E - 1 : ℕ)) (sub_nonneg.mpr hpi)
  refine ⟨Φ.target, b, Φ.open_target, hpoint, hsub, hsm,
    (fun _ _ => le_rfl), rfl, ?_⟩
  rw [hop]
  nlinarith

/-- The actual squared distance has a genuine smooth local upper support with
Bamler's dimension constant, including cut-locus pairs and the diagonal. -/
theorem exists_distance_sq_energy_upper_support
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hSR : ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x y : M) :
    ∃ (W : Set (ℝ × M × M)) (b : ℝ → M → M → ℝ),
      IsOpen W ∧ (t, x, y) ∈ W ∧ W ⊆ J ×ˢ univ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M × M => b q.1 q.2.1 q.2.2) W ∧
      (∀ q ∈ W, (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 ≤
        b q.1 q.2.1 q.2.2) ∧
      b t x y = (riemannianEDistOf (g t) x y).toReal ^ 2 ∧
      -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) ≤
        twoPointHeatOperator g b t x y := by
  classical
  by_cases hxy : x = y
  · subst y
    exact distance_sq_upper_support_diagonal g hJ hg ht x
  · exact distance_sq_upper_support_off_diagonal g hJ hg ht hSR x y hxy

/-- A smooth lower contact test from past times obeys the actual two-point heat
inequality. Interior-time lower tests imply this hypothesis by restriction. -/
theorem twoPointHeatOperator_distance_sq_lower_test
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hSR : ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x y : M) (ψ : ℝ → M → M → ℝ)
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) 2
      (fun q : ℝ × M × M => ψ q.1 q.2.1 q.2.2) (t, x, y))
    (hcontact : ψ t x y = (riemannianEDistOf (g t) x y).toReal ^ 2)
    (hlower : ∀ᶠ q : ℝ × M × M in 𝓝[{q | q.1 ≤ t}] (t, x, y),
      ψ q.1 q.2.1 q.2.2 ≤ (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) :
    -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) ≤
      twoPointHeatOperator g ψ t x y := by
  obtain ⟨W, b, hW, hpoint, _, hb, hupper, hbu, hbound⟩ :=
    exists_distance_sq_energy_upper_support g hJ hg ht hSR x y
  have hbAt := hb.contMDiffAt (hW.mem_nhds hpoint)
  have hbt : DifferentiableAt ℝ (fun s => b s x y) t := by
    have h : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => b s x y) t :=
      hbAt.comp t (contMDiff_id.prodMk
        (contMDiff_const.prodMk contMDiff_const)).contMDiffAt
    exact h.contDiffAt.differentiableAt (by simp)
  have hψt : DifferentiableAt ℝ (fun s => ψ s x y) t := by
    have h : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (fun s => ψ s x y) t :=
      hψ.comp t (contMDiff_id.prodMk
        (contMDiff_const.prodMk contMDiff_const)).contMDiffAt
    exact h.contDiffAt.differentiableAt (by decide)
  have hbAt2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) 2
      (fun q : ℝ × M × M => b q.1 q.2.1 q.2.2) (t, x, y) :=
    hbAt.of_le (by simp)
  have hmapX : ContMDiffAt I (𝓘(ℝ, ℝ).prod (I.prod I)) 2
      (fun z : M => (t, z, y)) x :=
    (contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)).contMDiffAt
  have hmapY : ContMDiffAt I (𝓘(ℝ, ℝ).prod (I.prod I)) 2
      (fun z : M => (t, x, z)) y :=
    (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)).contMDiffAt
  have hbx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => b t z y) x :=
    hbAt2.comp (f := fun z : M => (t, z, y)) x hmapX
  have hby : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => b t x z) y :=
    hbAt2.comp (f := fun z : M => (t, x, z)) y hmapY
  have hψx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => ψ t z y) x :=
    hψ.comp (f := fun z : M => (t, z, y)) x hmapX
  have hψy : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => ψ t x z) y :=
    hψ.comp (f := fun z : M => (t, x, z)) y hmapY
  have hup : ∀ᶠ q : ℝ × M × M in 𝓝 (t, x, y),
      (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 ≤ b q.1 q.2.1 q.2.2 :=
    eventually_of_mem (hW.mem_nhds hpoint) hupper
  exact twoPointHeatOperator_lower_test_of_upper_support g
    (u := fun s p q => (riemannianEDistOf (g s) p q).toReal ^ 2) (b := b) (ψ := ψ)
    (BoundarylessManifold.isInteriorPoint (I := I))
    (BoundarylessManifold.isInteriorPoint (I := I)) hbt hψt hbx hby hψx hψy
    hbu hcontact (hup.filter_mono nhdsWithin_le_nhds) hlower hbound

end DifferentialGeometry.Geometry.Riemannian
