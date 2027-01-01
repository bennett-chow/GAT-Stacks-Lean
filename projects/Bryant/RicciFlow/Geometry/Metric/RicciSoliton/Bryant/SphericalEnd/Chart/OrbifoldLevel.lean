/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.TransverseLevel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.LevelTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Exterior

/-! # Spherical level construction on the regular exterior of an orbifold

Compactness and connectedness at infinity are conditions on the original
orbifold. The normal flow is constructed in its regular exterior, where the
lower end of that exterior need not be metrically complete.
-/

noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.ODE BryantBlueprint
namespace BryantOrbifold.SmoothExterior

variable {X : Type*} [TopologicalSpace X] {A : Atlas X} {g : RiemannianMetric A}
  {f : SmoothFunction A} {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
  [IsManifold model ∞ N] (E : SmoothExterior g f N)

/-- Properness of the ambient potential gives compact potential bands on the
regular exterior, including at levels with nonempty lower boundary. -/
theorem isCompact_potential_band (hproper : IsProperMap (f : X → ℝ)) {a : ℝ}
    (ha : E.threshold < a) (b : ℝ) : IsCompact (E.potential ⁻¹' Icc a b) := by
  let K := f ⁻¹' Icc a b
  have hKt : K ⊆ E.project.target := by
    intro p hp
    rw [E.target_eq]
    exact ha.trans_le hp.1
  have hK : IsCompact K := hproper.isCompact_preimage isCompact_Icc
  have he : E.project.symm '' K = E.potential ⁻¹' Icc a b := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      change E.potential (E.project.symm p) ∈ Icc a b
      rwa [E.potential_symm (hKt hp)]
    · intro hy
      refine ⟨E.project y,?_,E.project.left_inv (E.mem_source y)⟩
      change f (E.project y) ∈ Icc a b
      rwa [E.potential_project]
  rw [← he]
  exact hK.image_of_continuousOn (E.project.continuousOn_symm.mono hKt)

local notation "S" => Metric.sphere (0 : Euc 4) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

variable [T3Space N] [SigmaCompactSpace N]

/-- On every sufficiently high level, one transverse spherical neck initializes
a single normal chart on the entire end. Connectedness at infinity is used on
the orbifold carrying the soliton; no completeness of the regular locus is
required. -/
theorem eventually_normalEndChart_of_transverse_neck (hs : SolitonEquations g f)
    (hco : Tendsto (f : X → ℝ) (cocompact X) atTop)
    (hsc : Tendsto g.scalar (cocompact X) (𝓝 0))
    (hone : ∀ U ∈ cocompact X, ∃ W ∈ cocompact X, W ⊆ U ∧ IsPreconnected W) :
    ∀ᶠ c : ℝ in atTop, ∀ (Φ : PartialDiffeomorph P model (S × ℝ) N ∞) {l r : ℝ}, l < r →
      (∀ θ : S, ∀ t ∈ Icc l r, (θ,t) ∈ Φ.source) →
      (∀ θ : S, ∀ t ∈ Ioo l r, 0 < deriv (fun s => E.potential (Φ (θ,s))) t) →
      (∀ θ : S, E.potential (Φ (θ,l)) < c ∧ c < E.potential (Φ (θ,r))) →
      ∃ C : NormalEndChart E.metric E.potential, C.start < c ∧
        ∀ θ : S, ∃ t ∈ Ioo l r, C.chart (c • (θ : Euc 4)) = Φ (θ,t) := by
  have hproper := isProperMap_iff_tendsto_cocompact.mpr
    ⟨f.continuous,hco.mono_right atTop_le_cocompact⟩
  obtain ⟨K,hK,hKsc⟩ := mem_cocompact.mp (hsc.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨B,hB⟩ := hK.bddAbove_image f.continuous.continuousOn
  let a := max E.threshold (max B 0) + 1
  have hstart : E.threshold < a := by dsimp [a]; linarith [le_max_left E.threshold (max B 0)]
  have hB₀ : B < a := by
    dsimp [a]
    linarith [(le_max_left B 0).trans (le_max_right E.threshold (max B 0))]
  have ha : 0 < a + 1 := by
    dsimp [a]
    linarith [(le_max_right B 0).trans (le_max_right E.threshold (max B 0))]
  have hR (y : N) (hy : a < E.potential y) : metricScalarAt E.metric y < 1 := by
    rw [← E.scalar_project]
    apply hKsc
    intro hk
    have hb := hB (mem_image_of_mem (f : X → ℝ) hk)
    rw [E.potential_project] at hb
    linarith
  have hham (y : N) : metricScalarAt E.metric y + normGradSqFun E.metric E.potential y = 1 :=
    (E.soliton hs).hamilton y
  have hreg (y : N) (hy : a < E.potential y) : 0 < normGradSqFun E.metric E.potential y := by
    linarith [hR y hy,hham y]
  have hband := E.isCompact_potential_band hproper hstart
  obtain ⟨Z,hcomplete,_,hmove⟩ := exists_normalFlow_of_compact_bands
    E.metric E.potential E.potential.contMDiff hband hreg
  obtain ⟨W,hW,hWsub,hWconn⟩ := hone {p | a + 1 < f p} (hco.eventually_gt_atTop _)
  have hWt : W ⊆ E.project.target := by
    intro p hp
    rw [E.target_eq]
    have hh : a + 1 < f p := hWsub hp
    change E.threshold < f p
    linarith
  let U := E.project.symm '' W
  have hUconn : IsPreconnected U :=
    hWconn.image E.project.symm (E.project.continuousOn_symm.mono hWt)
  have hUsub {y : N} (hy : y ∈ U) : a + 1 < E.potential y := by
    obtain ⟨p,hp,rfl⟩ := hy
    rw [E.potential_symm (hWt hp)]
    exact hWsub hp
  obtain ⟨D,hD,hDW⟩ := mem_cocompact.mp hW
  obtain ⟨b,hb⟩ := hD.bddAbove_image f.continuous.continuousOn
  filter_upwards [eventually_gt_atTop b,eventually_gt_atTop (a+1)] with c hbc hac
  have hlevel : IsPreconnected {y : N | E.potential y = c} := by
    let R (y : N) := curveAt Z hcomplete y (c - E.potential y)
    have hcont : Continuous R := (contMDiff_curveAt Z Z.contMDiff hcomplete).continuous.comp
      ((continuous_const.sub E.potential.contMDiff.continuous).prodMk continuous_id)
    have hr : R '' U = {y : N | E.potential y = c} := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact hmove z (hUsub hz) c hac
      · intro hy
        change E.potential y = c at hy
        have hmem : E.project y ∈ W := by
          apply hDW
          intro h
          have hh := hb (mem_image_of_mem (f : X → ℝ) h)
          rw [E.potential_project,hy] at hh
          exact hbc.not_ge hh
        have hyU : y ∈ U := ⟨E.project y,hmem,E.project.left_inv (E.mem_source y)⟩
        refine ⟨y,hyU,?_⟩
        change curveAt Z hcomplete y (c - E.potential y) = y
        rw [hy,sub_self,curveAt_zero]
    rw [← hr]
    exact hUconn.image R hcont.continuousOn
  intro Φ l r hlr hΦ haxis hends
  obtain ⟨ι,hι,hrange,hmark⟩ := exists_sphericalLevel_of_transverse_neck
    Φ E.potential hlr hΦ haxis hends hlevel
  obtain ⟨C,hC,hinit⟩ := NormalEndChart.exists_of_sphericalLevel_of_compact_bands
    hham ha hac hband hR ι hι hrange
  refine ⟨C,hC ▸ hac,fun θ => ?_⟩
  obtain ⟨t,ht,he⟩ := hmark θ
  exact ⟨t,ht,(hinit θ).trans he⟩

end BryantOrbifold.SmoothExterior
