/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogPotentialEnergy

/-! # Smooth positive trials and the terminal Hermitian Hessian -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

open ComplexManifold

/-- Real diagonal of the invariant part of the physical Hessian. -/
def nativeHermitianHessian (g : Met) (P : Sc) (x : M) (u : TangentSpace II x) : ℝ :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  (hessFun g P x u u + hessFun g P x (J x u) (J x u)) / 2

/-- The scale is the full lag, including at proper comparison times. -/
def nativePositiveTrial (φ v : ℝ → Sc) (s T B b : ℝ) : Sc :=
  ContMDiffMap.const 1 +
    (1 / (T - s)) • (nativeFrozenPotential φ v b s + ContMDiffMap.const (B * (b - s) ^ 2))

/-- Take the limit only of the invariant part. The proper formula and
monotonicity hold on the original source. -/
def nativeFrozenHessianContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a s T B : ℝ) (φ v : ℝ → Sc),
    a < s → s < T → 0 ≤ B → nativeAffinePotentialPath S a T φ v →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) →
    let q := T - s
    let g := S.family.metric s
    let P := nativePositiveTrial φ v s T B
    (∀ b ∈ Ioo s T, ∀ x, P b x =
      1 + (nativeFrozenPotential φ v b s x + B * (b - s) ^ 2) / q) ∧
    (∀ x, MonotoneOn (fun b => P b x) (Ioo s T)) ∧
    (∀ b ∈ Ioo s T, ∀ x, ∀ u : TangentSpace II x,
      q * nativeHermitianHessian g (P b) x u =
        g.inner x u u - 2 * (b - s) * S.ricciAt s x (vec2 u u) -
          (S.family.metric b).inner x u u) ∧
    ∀ (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
      nativeTerminalMetricLimit S T W h → ∀ x : W, ∀ u : TangentSpace II x.val,
      Tendsto (fun b => q * nativeHermitianHessian g (P b) x.val u) (𝓝[<] T)
        (𝓝 (g.inner x.val u u - 2 * q * S.ricciAt s x.val (vec2 u u) - h.inner x u u))

open private frozen_form frozen_form_add frozen_form_mul frozen_ddc frozen_diagonal from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential
open private mixed_diagonal from RicciFlow.Geometry.Flow.RicciFlow.NativeMixedTraceLimit

variable {D : RealTimeInterval} {a s T B : ℝ}

private lemma trial_speed (S : SolutionOn (I := II) (M := M) D)
    {φ v : ℝ → Sc} (hS : IsSolutionOn S) (hp : nativeAffinePotentialPath S a T φ v)
    (hR : ∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) (x : M) :
    AntitoneOn (fun t => v t x - 2 * B * t) (Ioo a T) := by
  obtain ⟨q, H, hH⟩ := hp.2.2.2.2.1
  have hd (r : ℝ) (hr : r ∈ Ioo a T) :
      HasDerivAt (fun t => v t x - 2 * B * t) (-2 * S.scalar r x - 2 * B) r := by
    have hρ := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q (hp.1 hr) x
    have hne := (riemannianVolumeDensity_pos q (S.base.metric r) x).ne'
    have hv : HasDerivAt (fun t => v t x) (-2 * S.scalar r x) r := by
      have h := (((hρ.log hne).const_mul 2).add_const (H x))
      rw [mul_div_cancel_right₀ _ hne, mul_neg, ← neg_mul] at h
      apply h.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using hH t ht x
    have hh := hv.sub ((hasDerivAt_id' r).const_mul (2 * B))
    rw [mul_one] at hh
    exact hh
  exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => -2 * S.scalar r x - 2 * B)
    (convex_Ioo a T) (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => by linarith only [hR r (interior_subset hr) x])

private lemma trial_mono (S : SolutionOn (I := II) (M := M) D)
    {φ v : ℝ → Sc} (hS : IsSolutionOn S) (hp : nativeAffinePotentialPath S a T φ v)
    (hR : ∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) (hs : s ∈ Ioo a T) (x : M) :
    MonotoneOn (fun b => nativePositiveTrial φ v s T B b x) (Ioo s T) := by
  let Y (b : ℝ) := (b - s) * v s x + φ s x - φ b x + B * (b - s) ^ 2
  let f (b : ℝ) := v s x - v b x + 2 * B * (b - s)
  have hd (b : ℝ) (hb : b ∈ Ioo s T) : HasDerivAt Y (f b) b := by
    have h := hp.2.2.2.1 b ⟨hs.1.trans hb.1, hb.2⟩ x
    have hd' := (hasDerivAt_id' b).sub_const s
    convert ((((hd'.mul_const (v s x)).add_const (φ s x)).sub h).add
      ((hd'.pow 2).const_mul B)) using 1
    unfold f
    ring
  have hm : MonotoneOn Y (Ioo s T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f) (convex_Ioo s T)
      (fun b hb => (hd b hb).continuousAt.continuousWithinAt)
      (fun b hb => (hd b (interior_subset hb)).hasDerivWithinAt) ?_
    intro b hb
    have hb' : b ∈ Ioo s T := interior_subset hb
    have h := trial_speed S hS hp hR x hs ⟨hs.1.trans hb'.1, hb'.2⟩ hb'.1.le
    unfold f
    linarith only [h]
  intro b hb c hc hbc
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm hb hc hbc)
    (one_div_nonneg.mpr (sub_nonneg.mpr hs.2.le)))

omit [T2Space M] [SigmaCompactSpace M] in
private lemma trial_form (φ v : ℝ → Sc) (s T B b : ℝ) :
    frozen_form (nativePositiveTrial φ v s T B b) =
      (1 / (T - s)) • frozen_form (nativeFrozenPotential φ v b s) := by
  have hc (c : ℝ) : frozen_form (ContMDiffMap.const c : Sc) = 0 :=
    manifoldDdc_const (canonicalRealTangentJ (E := E) (M := M)) c contMDiff_const
  rw [nativePositiveTrial, frozen_form_add, hc, zero_add, frozen_form_mul,
    frozen_form_add, hc, add_zero]

private lemma trial_second (S : SolutionOn (I := II) (M := M) D)
    {φ v : ℝ → Sc} (hS : IsSolutionOn S) (hp : nativeAffinePotentialPath S a T φ v)
    (hs : s ∈ Ioo a T) (B b : ℝ) (hb : b ∈ Ioo s T) (x : M) (u : TangentSpace II x) :
    (T - s) * nativeHermitianHessian (S.family.metric s) (nativePositiveTrial φ v s T B b) x u =
      (S.family.metric s).inner x u u - 2 * (b - s) * S.ricciAt s x (vec2 u u) -
        (S.family.metric b).inner x u u := by
  obtain ⟨hg, hc⟩ := hp.2.1 s hs
  let P := nativePositiveTrial φ v s T B b
  let J := canonicalRealTangentJ (E := E) (M := M)
  have he : nativeHermitianHessian (S.family.metric s) P x u = frozen_form P x ![u, J x u] := by
    rw [← frozen_ddc]
    exact (exteriorDerivative_canonicalDC_twisted _ hg hc P x u u).symm
  refine Eq.trans ?_ (frozen_diagonal S hS hp b s ⟨hs.1.trans hb.1, hb.2⟩ hs x u)
  rw [he]
  unfold P
  rw [trial_form]
  change (T - s) * (1 / (T - s) *
    frozen_form (nativeFrozenPotential (E := E) φ v b s) x ![u, J x u]) = _
  have hq : 0 < T - s := sub_pos.mpr hs.2
  field_simp
  rfl

/-- The scalar lower bound orders the whole family. Its Hermitian second
derivative has a limit through the metric identity on the regular open. -/
theorem native_frozen_hessian (S : SolutionOn (I := II) (M := M) D) :
    nativeFrozenHessianContract S := by
  intro hS a s T B φ v has hst _ hp hR q g P
  have hs : s ∈ Ioo a T := ⟨has, hst⟩
  refine ⟨?_, trial_mono S hS hp hR hs, trial_second S hS hp hs B, ?_⟩
  · intro b _ x
    change 1 + 1 / q * (nativeFrozenPotential φ v b s x + B * (b - s) ^ 2) = _
    ring
  intro W h hm x u
  have hd : Tendsto (fun b => b - s) (𝓝[<] T) (𝓝 q) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const s)
  have hr := (hd.const_mul 2).mul_const (S.ricciAt s x.val (vec2 u u))
  refine ((hr.const_sub (g.inner x.val u u)).sub
    (mixed_diagonal S W h hm x u)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hst] with b hb
  exact (trial_second S hS hp hs B b hb x.val u).symm

end DifferentialGeometry.PDE.RicciFlow
end
