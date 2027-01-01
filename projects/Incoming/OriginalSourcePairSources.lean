/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSourcePair
import OriginalPairConservationSources
import OriginalAdjointTraceSources

/-! # Exact pairing anchored at compact scalar data -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- The scalar evolution is required to be smooth only after its source. -/
def nativeExactFromSourceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (c T : ℝ) (W : ℝ → ∀ x : M, TangentSpace I x),
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) T ×ˢ univ) →
  nativeExactPairRate S.family.metric c T W →
  ∀ (s b K V N M₀ : ℝ), c - T < s → s < b → b < c → s ∈ D.regular →
    0 ≤ K → 0 ≤ V → 0 ≤ N → 0 ≤ M₀ →
    ∀ U : Set ℝ, IsOpen U → U ⊆ D.regular → U ⊆ Ioo (c - T) c → Ioc s b ⊆ U →
    ∀ (h : C^∞⟮I, M; ℝ⟯) (u : ℝ → C^∞⟮I, M; ℝ⟯), HasCompactSupport h →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun τ => u τ x) (ΔG (S.family.metric t) (u t) x) t) →
    let Y := fun t => W (c - t)
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let B := fun t y => gradFun (g t) (u t) y
    let P : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) (u t) x (Y t x)
    let Q : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) h x (Y t x)
    (∀ t ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (g t) x) →
    (∀ t ∈ Ioc s b, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    (∀ t ∈ Ioc s b, ∀ x, (g t).inner x (Y t x) (Y t x) ≤ M₀) →
    (∀ d : ℝ, 0 < d → s + 2 * d ≤ b →
      ∃ L : C^∞⟮I, M; ℝ⟯, exceptionalSlabBounds S (s + d) d L) →
    (∀ t ∈ Ioc s b, ∀ x, |ΔG (g t) h x| ≤ N) →
    (∀ t ∈ Ioc s b, ∀ x, |u t x - h x| ≤ N * (t - s)) →
    (∀ t ∈ Ioo s b, slabLogLaplacian S t (b - t) ∧
      (∃ C : ℝ, ∀ r ∈ Icc t b, ∀ x, normGradSqFun (g r) (u r) x ≤ C) ∧
      slabAction S t (b - t) (fun r => frobeniusSqGradVector (g r) (B r))) →
    Integrable (P b) (μ b) ∧ Integrable (Q s) (μ s) ∧
      (∫ x, P b x ∂μ b) = ∫ x, Q s x ∂μ s

omit [I.Boundaryless] in
private lemma mass_bound (g : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {V M₀ : ℝ} (hm : 0 ≤ M₀)
    (hy : ∀ x, g.inner x (Y x) (Y x) ≤ M₀) :
    let μ := riemannianVolumeMeasure I M g
    let m := fun x => g.inner x (Y x) (Y x)
    IsFiniteMeasure μ ∧ μ.real univ ≤ V →
    Integrable m μ ∧ (∫ x, m x ∂μ) ≤ V * M₀ := by
  rintro μ m ⟨hμ, hv⟩
  have hc : Continuous m := (contMDiff_g_inner_of_smooth_sections g Y Y).continuous
  have hi : Integrable m μ := by
    refine (integrable_const M₀).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x (Y x))]
    exact hy x
  have he := integral_mono hi (integrable_const M₀) (show m ≤ fun _ => M₀ from hy)
  rw [integral_const, smul_eq_mul] at he
  exact ⟨hi, he.trans (mul_le_mul_of_nonneg_right hv hm)⟩

/-- Recover the differential pairing at s without prescribing a gradient trace there. -/
theorem native_exact_from_source {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeExactFromSourceContract S := by
  intro hS c T W hw hr s b K V N M₀ hcs hb hbc hs hk hv hn hm U ho hj hU hu
    h u hh hf hd Y g μ B P Q hK hV hM hl hN hF hi
  let J := D.regular ∩ Ioo (c - T) c
  have hJ : Icc s b ⊆ J := by
    intro t ht
    refine ⟨?_, hcs.trans_le ht.1, ht.2.trans_lt hbc⟩
    rcases ht.1.eq_or_lt with he | hlt
    · exact he ▸ hs
    · exact hj (hu ⟨hlt, ht.2⟩)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hy : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (J ×ˢ univ) := by
    refine hw.comp hrev.contMDiffOn ?_
    intro p hp
    have ht := hp.1.2
    exact ⟨⟨by dsimp only; linarith only [ht.2], by dsimp only; linarith only [ht.1]⟩, hp.2⟩
  refine native_source_pair S hS s b J hb (D.regular_isOpen.inter isOpen_Ioo)
    inter_subset_left hJ h u Y hh hy ?_ ?_
  · intro t ht
    obtain ⟨hL, ⟨C, hC⟩, hH⟩ := hi t ht
    have hm' (r : ℝ) (h' : r ∈ Icc 0 (b - t)) : t + r ∈ Icc t b :=
      ⟨by linarith only [h'.1], by linarith only [h'.2]⟩
    have ha (r : ℝ) (h' : r ∈ Icc 0 (b - t)) : t + r ∈ Ioc s b :=
      ⟨ht.1.trans_le (hm' r h').1, (hm' r h').2⟩
    have H := native_exact_interior S hS c T W hw hr U ho hj hU u hf hd t (b - t)
      (max C M₀) (sub_pos.mpr ht.2) (hm.trans (le_max_right _ _))
      (fun r h' => hu (ha r h')) hL (fun r h' => (hV _ (ha r h')).1)
      (fun r h' x => (hC _ (hm' r h') x).trans (le_max_left _ _))
      (fun r h' x => (hM _ (ha r h') x).trans (le_max_right _ _)) hH
    rwa [show t + (b - t) = b by ring] at H
  · let D' : RealTimeInterval :=
      { D with
        regular := U
        regular_subset := hj.trans D.regular_subset
        regular_isOpen := ho
        regular_mem_nhds := fun h' => D.regular_mem_nhds (hj h') }
    let S' := S.timeRestrict D'
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hS' : IsSolutionOn S' :=
      isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hj
    have hvol (d : ℝ) (he : 0 < d) (hdb : s + 2 * d ≤ b) :
        slabVolumeBound S' (s + d) d V ∧
        ∃ L : C^∞⟮I, M; ℝ⟯, exceptionalSlabBounds S' (s + d) d L := by
      refine ⟨?_, hl d he hdb⟩
      intro r h'
      exact hV (s + d + r) ⟨by linarith only [he, h'.1], by linarith only [hdb, h'.2]⟩
    obtain ⟨C, hc, hclock⟩ := native_adjoint_trace S' hS' s b K V N hb hk hv hn hu hK
      hvol h u hf (fun t ht => hd t (hu ht)) hN hF
    refine ⟨C * (V * M₀), ?_⟩
    intro d he hdb
    obtain ⟨t, ht, ht'⟩ := hclock d he hdb.le
    have ha : t ∈ Ioc s b := ⟨by linarith only [he, ht.1], ht.2.trans hdb.le⟩
    have hty := hJ (Ioc_subset_Icc_self ha)
    have hsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y : M => (⟨y, Y t y⟩ : TangentBundle I M)) :=
      contMDiffOn_univ.mp (hy.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y _ => ⟨hty, mem_univ y⟩))
    let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨Y t, hsm⟩
    obtain ⟨hz, hbound⟩ := mass_bound (g t) Z hm (hM t ha) (hV t ha)
    have htest := (ht' Z hz).2.trans (mul_le_mul_of_nonneg_left hbound
      (mul_nonneg hc.le he.le))
    refine ⟨t, ht, ?_⟩
    have heq : (fun x => P t x - Q t x) = fun x =>
        (g t).inner x (Z x) (gradFun (g t) (u t) x) -
        (g t).inner x (Z x) (gradFun (g t) h x) := by
      funext x
      rw [inner_gradFun_right, inner_gradFun_right]
      rfl
    rw [heq]
    exact htest.trans_eq (by ring)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_exact_from_source))


end DifferentialGeometry.PDE.RicciFlow
end
