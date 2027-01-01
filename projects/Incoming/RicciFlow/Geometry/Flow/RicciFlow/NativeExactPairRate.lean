/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowBochner
import RicciFlow.Geometry.Flow.RicciFlow.CanonicalAmbientAdjoint
import DifferentialGeometry.Analysis.Calculus.FiniteDimension
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

/-! # Differential transport tested on the physical adjoint density -/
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
variable [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- Physical time increases as the lag decreases. The last scalar term is the volume rate
with its sign reversed so it cancels on integration in the moving volume. -/
def nativeExactPairRate (g : ℝ → SmoothRiemannianMetric I M)
    (c T : ℝ) (W : ℝ → ∀ x : M, TangentSpace I x) : Prop :=
  let Y := fun t => W (c - t)
  let L := fun t => rawBundleConnLap (g t) (LeviCivita (g t))
  let J := Ioo (c - T) c
  (∀ t ∈ J, ∀ x, HasDerivAt (fun s => Y s x)
    (-L t (Y t) x + ricciSharp (g t) x (Y t x) + metricScalarAt (g t) x • Y t x) t) ∧
  ∀ (U : Set ℝ), IsOpen U → U ⊆ J →
    ∀ u : ℝ → C^∞⟮I, M; ℝ⟯,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun s => u s x) (ΔG (g t) (u t) x) t) →
    ∀ t ∈ U, ∀ x,
      let B := fun y => gradFun (g t) (u t) y
      let P : ℝ → ℝ := fun s => mfderiv I 𝓘(ℝ) (u s) x (Y s x)
      HasDerivAt P ((g t).inner x (L t B x) (Y t x) -
        (g t).inner x (B x) (L t (Y t) x) + metricScalarAt (g t) x * P t) t

/-- Inputs consist of the conjugate scalar equation and the already constructed
weighted adjoint field on the original carrier. -/
def nativeExactPairRateContract (g : ℝ → SmoothRiemannianMetric I M)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T : ℝ) : Prop :=
  (∀ t ∈ Ioo (c - T) c, ∀ x, 0 < k t x) →
  (∀ t ∈ Ioo (c - T) c, ∀ x, HasDerivAt (fun s => k s x)
    (-ΔG (g t) (k t) x + metricScalarAt (g t) x * k t x) t) →
  ∀ W : ℝ → ∀ x : M, TangentSpace I x,
    nativeWeightedAdjointFieldContract (fun r => g (c - r))
      (fun r x => k (c - r) x) c T W →
    nativeExactPairRate g c T W

open DifferentialGeometry.Analysis

private lemma physical_product (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (hp : 0 < f x) :
    let L := rawBundleConnLap g (LeviCivita g)
    let B := (LeviCivita g).toFun X x (gradientFun g (fun y => Real.log (f y)) x)
    f x • (-L X x - (2 : ℝ) • B + ricciSharp g x (X x)) +
        (-ΔG g f x + metricScalarAt g x * f x) • X x =
      -L (fun y => f y • X y) x + ricciSharp g x (f x • X x) +
        metricScalarAt g x • (f x • X x) := by
  have hl : laplacian (LeviCivita g) g f x = ΔG g f x := laplacian_levi_eq g f.contMDiff x
  dsimp only
  rw [tangent_rough_product g f f.contMDiff X x, hl,
    gradientFun_log g (f.contMDiff.mdifferentiableAt (by simp)) hp, map_smul, map_smul]
  rw [smul_add, smul_sub, smul_neg, smul_comm (f x) (2 : ℝ), smul_inv_smul₀ hp.ne',
    add_smul, neg_smul, mul_smul]
  abel

private lemma physical_density (g : ℝ → SmoothRiemannianMetric I M)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T : ℝ) (W : ℝ → ∀ x : M, TangentSpace I x)
    (hp : ∀ t ∈ Ioo (c - T) c, ∀ x, 0 < k t x)
    (hd : ∀ t ∈ Ioo (c - T) c, ∀ x, HasDerivAt (fun s => k s x)
      (-ΔG (g t) (k t) x + metricScalarAt (g t) x * k t x) t)
    (hw : nativeWeightedAdjointFieldContract (fun r => g (c - r))
      (fun r x => k (c - r) x) c T W) (t : ℝ) (ht : t ∈ Ioo (c - T) c) (x : M) :
    HasDerivAt (fun s => W (c - s) x)
      (-rawBundleConnLap (g t) (LeviCivita (g t)) (W (c - t)) x +
        ricciSharp (g t) x (W (c - t) x) + metricScalarAt (g t) x • W (c - t) x) t := by
  let X := fun r (y : M) => (k (c - r) y)⁻¹ • W r y
  have hr : c - t ∈ Ioo (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => (⟨y, X (c - t) y⟩ : TangentBundle I M)) :=
    contMDiffOn_univ.mp (hw.1.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr, mem_univ y⟩))
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨X (c - t), hs⟩
  have ht' : HasDerivAt (fun s => X (c - s) x)
      (-rawBundleConnLap (g (c - (c - t))) (LeviCivita (g (c - (c - t)))) Z x -
        (2 : ℝ) • (LeviCivita (g (c - (c - t)))).toFun Z x
          (gradientFun (g (c - (c - t))) (fun y => Real.log (k (c - (c - t)) y)) x) +
        ricciSharp (g (c - (c - t))) x (Z x)) (c - (c - t)) :=
    (hw.2.2 (c - t) hr x).2.2
  rw [sub_sub_cancel] at ht'
  have h := (hd t ht x).smul ht'
  have hv (s : ℝ) (h' : s ∈ Ioo (c - T) c) (y : M) :
      W (c - s) y = k s y • X (c - s) y := by
    dsimp only [X]
    rw [sub_sub_cancel, smul_inv_smul₀ (hp s h' y).ne']
  have hlocal : (fun s => W (c - s) x) =ᶠ[𝓝 t] fun s => k s x • X (c - s) x :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (fun s h' => hv s h' x)
  have he : W (c - t) = fun y => k t y • Z y := funext (hv t ht)
  have hprod := physical_product (g t) (k t) Z x (hp t ht x)
  change HasDerivAt (fun s => k s x • X (c - s) x) _ t at h
  have h' := h.congr_deriv hprod
  have hfin := h'.congr_of_eventuallyEq hlocal
  rw [he]
  exact hfin

private lemma differential_rate (g : ℝ → SmoothRiemannianMetric I M)
    (U : Set ℝ) (ho : IsOpen U) (u : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ U, ∀ x, HasDerivAt (fun s => u s x) (ΔG (g t) (u t) x) t)
    (t : ℝ) (ht : t ∈ U) (x : M) :
    HasDerivAt (fun s => (mfderiv I 𝓘(ℝ) (u s) x : TangentSpace I x →L[ℝ] ℝ))
      (mfderiv I 𝓘(ℝ) (ΔG (g t) (u t)) x) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have he := fixedBaseOnRegularity_of_timeDerivWithin (I := I)
    (timeSet := U) (regularSet := U) (u := (univ : Set M))
    (F := fun s y => u s y) (Ft := fun s => ΔG (g s) (u s)) Subset.rfl
    (fun h => ho.mem_nhds h)
    (fun _ h y _ => (hu.contMDiffAt
      ((ho.prod isOpen_univ).mem_nhds ⟨h, mem_univ y⟩)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun s _ y _ => (u s).contMDiff.mdifferentiable (by simp) y)
    (fun s _ y _ => (Δ_g_contMDiff (g s) (u s)).mdifferentiable (by simp) y)
    (fun s h y => (hd s h y).hasDerivWithinAt)
  exact hasDerivAt_clm_apply.mpr fun v =>
    (he t ht x (mem_univ x) v).hasDerivAt (ho.mem_nhds ht)

private lemma exact_commutator (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I, M; ℝ⟯) (x : M) (w : TangentSpace I x) :
    let B := fun y => gradFun g u y
    g.inner x (rawBundleConnLap g (LeviCivita g) B x) w =
      g.inner x (gradFun g (ΔG g u) x) w + g.inner x (B x) (ricciSharp g x w) := by
  intro B
  by_cases he : Module.finrank ℝ E = 0
  · have : Subsingleton (TangentSpace I x) :=
      show Subsingleton E from Module.finrank_zero_iff.mp he
    simp only [Subsingleton.elim w 0, map_zero, zero_add]
  have : NeZero (Module.finrank ℝ E) := ⟨he⟩
  have hb : g.inner x (rawBundleConnLap g (LeviCivita g) B x) w =
      g.inner x (gradFun g (ΔG g u) x) w + g.inner x (ricciSharp g x (B x)) w :=
    heartOfBochnerInner_holds g u.contMDiff x w
  rw [hb, inner_ricciSharp, inner_ricciSharp_right, ricciTensor_symm g x w]

private lemma pair_rate_algebra (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I, M; ℝ⟯) (x : M) (w l : TangentSpace I x) :
    let B := fun y => gradFun g u y
    let du : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) u x
    let dL : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (ΔG g u) x
    dL w + du (-l + ricciSharp g x w + metricScalarAt g x • w) =
      g.inner x (rawBundleConnLap g (LeviCivita g) B x) w -
        g.inner x (B x) l + metricScalarAt g x * du w := by
  intro B du dL
  have he (v : TangentSpace I x) : du v = g.inner x (B x) v := (inner_gradFun g u x v).symm
  have hd : dL w = g.inner x (gradFun g (ΔG g u) x) w :=
    (inner_gradFun g (ΔG g u) x w).symm
  rw [exact_commutator g u x w, hd, he, map_add, map_add, map_neg, map_smul,
    smul_eq_mul, he]
  dsimp only [B]
  ring

/-- Recover the physical equation and cancel the Ricci terms before any integration. -/
theorem native_exact_pair_rate (g : ℝ → SmoothRiemannianMetric I M)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T : ℝ) : nativeExactPairRateContract g k c T := by
  intro hp hd W hw
  unfold nativeExactPairRate
  intro Y L J
  have hY := physical_density g k c T W hp hd hw
  refine ⟨hY, ?_⟩
  intro U ho hU u hu hheat t ht x B P
  have he := (differential_rate g U ho u hu hheat t ht x).clm_apply (hY t (hU ht) x)
  exact he.congr_deriv (pair_rate_algebra (g t) (u t) x (Y t x) (L t (Y t) x))

end DifferentialGeometry.PDE.RicciFlow
end
