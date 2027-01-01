/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalTest
import OriginalSourcePairSources

/-! # Both endpoint integrals for compact scalar transport -/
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

/-- Compact-source transport for the actual adjoint density, including both end clocks. -/
def nativeCompactTransportContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (c T : ℝ) (W : ℝ → ∀ x : M, TangentSpace I x),
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) T ×ˢ univ) →
  nativeExactPairRate S.family.metric c T W →
  ∀ (s K V N M₀ : ℝ), c - T < s → s < c → s ∈ D.regular →
    0 ≤ K → 0 ≤ V → 0 ≤ N → 0 ≤ M₀ →
    ∀ U : Set ℝ, IsOpen U → U ⊆ D.regular → Ioc s c ⊆ U →
    ∀ (h : C^∞⟮I, M; ℝ⟯) (k u : ℝ → C^∞⟮I, M; ℝ⟯) (Z : ∀ x : M, TangentSpace I x),
    HasCompactSupport h →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (U ×ˢ (univ : Set M)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun τ => u τ x) (ΔG (S.family.metric t) (u t) x) t) →
    let Y := fun t => W (c - t)
    let X := fun t x => (k t x)⁻¹ • Y t x
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let B := fun t y => gradFun (g t) (u t) y
    (∀ t ∈ Ioc s c, (∀ x, 0 < k t x) ∧ (∫ x, k t x ∂μ t) = 1) →
    (∀ t ∈ Ioo s c, ∀ x, (g t).inner x (X t x) (X t x) ≤ 1) →
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) →
    (∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1) →
    nativeLocalCovectorTrace g k c X Z →
    (∀ t ∈ Ioo s c, ∀ x, -K ≤ metricScalarAt (g t) x) →
    (∀ t ∈ Ioo s c, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    (∀ t ∈ Ioo s c, ∀ x, (g t).inner x (Y t x) (Y t x) ≤ M₀) →
    (∀ d : ℝ, 0 < d → s + 2 * d < c →
      ∃ L : C^∞⟮I, M; ℝ⟯, exceptionalSlabBounds S (s + d) d L) →
    (∀ t ∈ Ioo s c, ∀ x, |ΔG (g t) h x| ≤ N) →
    (∀ t ∈ Ioo s c, ∀ x, |u t x - h x| ≤ N * (t - s)) →
    (∀ t ∈ Ioo s c, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ Icc t c, ∀ x, normGradSqFun (g r) (u r) x ≤ C ^ 2) →
    (∀ b ∈ Ioo s c, ∀ t ∈ Ioo s b, slabLogLaplacian S t (b - t) ∧
      slabAction S t (b - t) (fun r => frobeniusSqGradVector (g r) (B r))) →
    let F := fun x => k c x * (g c).inner x (Z x) (B c x)
    let Q : M → ℝ := fun x => mfderiv I 𝓘(ℝ) h x (Y s x)
    Integrable F (μ c) ∧ Integrable Q (μ s) ∧ (∫ x, F x ∂μ c) = ∫ x, Q x ∂μ s

/-- Both traces evaluated against the same physical density and original terminal field. -/
theorem native_compact_transport {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeCompactTransportContract S := by
  intro hS c T W hw hr s K V N M₀ hcs hsc hs hk hv hn hm U ho hj hU h k u Z hh hf hu hd
    Y X g μ B hp hx hz hZ hweak hK hV hM hl hN hF hC hA F Q
  let P : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) (u t) x (Y t x)
  have hsrc (b : ℝ) (hb : b ∈ Ioo s c) :
      Integrable (P b) (μ b) ∧ Integrable Q (μ s) ∧
        (∫ x, P b x ∂μ b) = ∫ x, Q x ∂μ s := by
    let J := U ∩ Ioo s c
    have hsub : Ioc s b ⊆ Ioo s c := fun _ ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
    have hsub' : Ioc s b ⊆ J := fun _ ht => ⟨hU (Ioo_subset_Ioc_self (hsub ht)), hsub ht⟩
    have hJ : J ⊆ Ioo (c - T) c := fun _ ht => ⟨hcs.trans ht.2.1, ht.2.2⟩
    refine native_exact_from_source S hS c T W hw hr s b K V N M₀ hcs hb.1 hb.2 hs hk hv hn hm
      J (ho.inter isOpen_Ioo) (inter_subset_left.trans hj) hJ hsub' h u hh
      (hu.mono (Set.prod_mono inter_subset_left Subset.rfl)) (fun t ht => hd t ht.1)
      (fun t ht => hK t (hsub ht)) (fun t ht => hV t (hsub ht)) (fun t ht => hM t (hsub ht))
      (fun d he hdb => hl d he (hdb.trans_lt hb.2)) (fun t ht => hN t (hsub ht))
      (fun t ht => hF t (hsub ht)) ?_
    intro t ht
    obtain ⟨C, _, he⟩ := hC t (hsub (Ioo_subset_Ioc_self ht))
    exact ⟨(hA b hb t ht).1, ⟨C ^ 2, fun r h' => he r ⟨h'.1, h'.2.trans hb.2.le⟩⟩,
      (hA b hb t ht).2⟩
  obtain ⟨a, ha⟩ := exists_between hsc
  obtain ⟨C, hc, hq⟩ := hC a ha
  have hi : Icc a c ⊆ Ioc s c := fun _ ht => ⟨ha.1.trans_le ht.1, ht.2⟩
  have he : Integrable F (μ c) ∧ (∫ x, F x ∂μ c) = ∫ x, Q x ∂μ s := by
    refine native_terminal_test S hS a c C _ U ha.2 hc ho hj (hi.trans hU)
      k u X Z hf hu (fun t ht => hp t (hi ht)) hq ?_ hz hZ hweak ?_
    · intro t ht
      have ht' : t ∈ Ioo s c := ⟨ha.1.trans ht.1, ht.2⟩
      have hlag : c - t ∈ Ioo (0 : ℝ) T :=
        ⟨sub_pos.mpr ht.2, by linarith only [ht'.1, hcs]⟩
      have hy : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun x : M => (⟨x, Y t x⟩ : TangentBundle I M)) :=
        contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
          (fun y _ => ⟨hlag, mem_univ y⟩))
      have hρ := (k t).contMDiff.inv₀ (fun x => ((hp t (Ioo_subset_Ioc_self ht')).1 x).ne')
      exact ⟨(hρ.smul_section hy).continuous.measurable, hx t ht'⟩
    · intro t ht
      have ht' : t ∈ Ioo s c := ⟨ha.1.trans ht.1, ht.2⟩
      refine Eq.trans ?_ (hsrc t ht').2.2
      apply integral_congr_ae
      filter_upwards with x
      change k t x * (g t).inner x ((k t x)⁻¹ • Y t x) (B t x) = P t x
      rw [map_smul, smul_apply, smul_eq_mul,
        mul_inv_cancel_left₀ ((hp t (Ioo_subset_Ioc_self ht')).1 x).ne']
      exact inner_gradFun_right (g t) (u t) x (Y t x)
  exact ⟨he.1, (hsrc a ha).2.1, he.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_compact_transport))


end DifferentialGeometry.PDE.RicciFlow
end
