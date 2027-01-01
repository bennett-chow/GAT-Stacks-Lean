/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdensitysign
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Recover the regular density from the local scalar solution -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Tensor.Coordinates

/-- Divide the physical top volume by the exponential of half the velocity
at this clock. Each coefficient uses the centered chart of its own point. -/
def nativeDiscPointObservedDensity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ)
    (t : ℝ) (x : V) : ℝ :=
  let f := fun y => (1 - t / T) * H x y + t / T * K x y + Φ t y
  let G := fun u w : TangentSpace 𝓘(ℝ, F) x => localDdc f x u (J x w)
  let e := fun i => chartBasisVecFiber (I := 𝓘(ℝ, F)) x i x
  let B := Matrix.of fun i j => G (e i) (e j)
  ((Module.finrank ℂ F).factorial : ℝ) * Real.sqrt B.det / Real.exp (deriv (fun s => Φ s x) t / 2)

/-- Agreement on a dense image suffices. Pass to ratios in a common
physical volume before extending the identity to all regular points. -/
def nativeDiscMarkingPointclockratioContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] {W : Type*} (i : W → V), DenseRange i →
    ∀ T t₀ : ℝ, t₀ ∈ Ioo 0 T →
    ∀ (H K : V → V → ℝ) (A B : Form F V 2), nativeDiscPointModel H A →
    nativeDiscPointModel K B → ∀ Φ : ℝ → V → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) →
    (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) →
    (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, F) x, u ≠ 0 →
      0 < localDdc (fun y => (1 - t / T) * H x y + t / T * K x y + Φ t y) x u (J x u)) →
    let R := nativeDiscPointObservedDensity (F := F) T H K Φ
    (∀ t ∈ Ioo 0 T, ∀ x, R t (i x) = R t₀ (i x)) →
      (∀ t ∈ Ioo 0 T, R t = R t₀) ∧ nativeDiscPointLeviFlow (F := F) T H K Φ (R t₀)

open ComplexManifold.LocalPotentialEnergyConvergence
open private closed_add closed_smul from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
open private scalar_slices from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointscalar
open private levi_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)

omit [FiniteDimensional ℂ F] in
private lemma observed_speed {T : ℝ} (Φ : ℝ → V → ℝ)
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    Continuous (fun x => deriv (fun s => Φ s x) t) ∧
    ∀ x, HasDerivAt (fun s => Φ s x) (deriv (fun s => Φ s x) t) t := by
  constructor
  · let Ψ := fun t x => derivWithin (fun r => Φ r x) (Ioo 0 T) t
    obtain ⟨ν, hν⟩ := scalar_slices Ψ (contMDiffOn_derivWithin_fst isOpen_Ioo.uniqueDiffOn h)
    apply (ν t).contMDiff.continuous.congr
    intro x
    rw [hν t ht]
    exact derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  intro x
  have hp := h.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show (t, x) ∈ Ioo 0 T ×ˢ (univ : Set V) from ⟨ht, trivial⟩))
  have hd : DifferentiableAt ℝ (fun r => Φ r x) t :=
    (contMDiffAt_iff_contDiffAt.mp
      (hp.comp t (contMDiffAt_id.prodMk (contMDiffAt_const (c := x))))).differentiableAt (by simp)
  exact hd.hasDerivAt

private lemma observed_metric (T t : ℝ) (H K : V → V → ℝ) (A B : Form F V 2)
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    (Φ : ℝ → V → ℝ) (f : C^∞⟮II, V; ℝ⟯) (hf : ⇑f = Φ t)
    (hp : ∀ x : V, ∀ u : TangentSpace II x, u ≠ 0 →
      0 < localDdc (fun y => (1 - t / T) * H x y + t / T * K x y + Φ t y) x u (J x u)) :
    ∃ g : SmoothRiemannianMetric II V, ∀ x,
      nativeDiscPointObservedDensity (F := F) T H K Φ t x =
        ((Module.finrank ℂ F).factorial : ℝ) * chartDensity g x x /
          Real.exp (deriv (fun s => Φ s x) t / 2) := by
  let χ := T⁻¹ • (B - A)
  have hχ : IsClosedReal11 χ := by
    apply closed_smul
    rw [sub_eq_add_neg, ← neg_one_smul ℝ A]
    exact closed_add _ _ hb.1 (closed_smul _ _ ha.1)
  let L := A + t • χ + manifoldDdc J f f.contMDiff
  have hl : IsClosedReal11 L := closed_add _ _ (closed_add _ _ ha.1 (closed_smul t χ hχ))
    ⟨by rw [exteriorDerivative_manifoldDdc], isReal11_manifoldDdc f.contMDiff⟩
  let G := fun x (u w : TangentSpace II x) =>
    localDdc (fun y => (1 - t / T) * H x y + t / T * K x y + Φ t y) x u (J x w)
  have he (x) (u w : TangentSpace II x) : L x ![u, J x w] = G x u w := by
    change A x ![u, J x w] + t * χ x ![u, J x w] +
      manifoldDdc J f f.contMDiff x ![u, J x w] = _
    rw [manifoldDdc_eq_localDdc, hf]
    exact (levi_pair T t H K A B ha hb (Φ t)
      (by rw [← hf]; exact f.contMDiff) x u (J x w)).symm
  have hpos : ∀ x, FCapacityCanonicalApproximation.PosAt L x := by
    intro x u hu
    rw [he]
    exact hp x u hu
  let g := formMetric L hl.2 hpos
  have hm := metricOfForm_formMetric L hl.2 hpos
  refine ⟨g, fun x => ?_⟩
  let e := fun i => chartBasisVecFiber (I := II) x i x
  have hmat : chartGramMatrix g x x = Matrix.of fun i j => G x (e i) (e j) := by
    ext i j
    exact (hm x (e i) (e j)).trans (he x _ _)
  rw [chartDensity, hmat]
  rfl

variable [T2Space V] [SigmaCompactSpace V]

private lemma normalized_continuous (g₀ g : SmoothRiemannianMetric II V)
    (v : V → ℝ) (hv : Continuous v) (N : ℝ) :
    Continuous (fun x => N * chartDensity g x x / Real.exp (v x / 2) /
      chartDensity g₀ x x) := by
  have hc := (riemannianVolumeDensity_contMDiff g₀ g).continuous
  have hd := (continuous_const (y := N) |>.mul hc).div (hv.div_const 2).rexp
    (fun x => (Real.exp_pos _).ne')
  apply hd.congr
  intro x
  change N * riemannianVolumeDensity g₀ g x / Real.exp (v x / 2) = _
  rw [riemannianVolumeDensity_apply_of_mem_chart_source g₀ g x (mem_chart_source F x),
    ← mul_div_assoc, div_right_comm]

private lemma observed_extension {W : Type*} (i : W → V) (hi : DenseRange i)
    (q g : SmoothRiemannianMetric II V) (u v : V → ℝ) (hu : Continuous u) (hv : Continuous v)
    (N : ℝ) (R S : V → ℝ)
    (hR : ∀ x, R x = N * chartDensity g x x / Real.exp (v x / 2))
    (hS : ∀ x, S x = N * chartDensity q x x / Real.exp (u x / 2))
    (h : ∀ x, R (i x) = S (i x)) : R = S := by
  have hc : Continuous (fun x => R x / chartDensity q x x) := by
    simp_rw [hR]
    exact normalized_continuous q g v hv N
  have hd : Continuous (fun x => S x / chartDensity q x x) := by
    simp_rw [hS]
    exact normalized_continuous q q u hu N
  have he := hi.equalizer hc hd (funext fun x => by simp only [Function.comp_apply, h x])
  funext x
  have hp : 0 < chartDensity q x x := chartDensity_pos q x (by
    simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source F x)
  exact (div_left_inj' hp.ne').mp (congrFun he x)

/-- Normalize by a fixed physical volume, use density of the comparison image,
then cancel the same positive chart coefficient at the original point. -/
theorem native_disc_marking_pointclockratio : nativeDiscMarkingPointclockratioContract := by
  intro E _ _ _ Y _ _ _ _ _ W i hi T t₀ ht₀ H K A B ha hb Φ hΦ hbd hp R h
  obtain ⟨f, hf⟩ := scalar_slices Φ hΦ
  obtain ⟨q, hq⟩ := observed_metric T t₀ H K A B ha hb Φ (f t₀) (hf t₀ ht₀) (hp t₀ ht₀)
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) : R t = R t₀ := by
    obtain ⟨g, hg⟩ := observed_metric T t H K A B ha hb Φ (f t) (hf t ht) (hp t ht)
    exact observed_extension i hi q g _ _ (observed_speed Φ hΦ t₀ ht₀).1
      (observed_speed Φ hΦ t ht).1 _ _ _ hg hq (h t ht)
  refine ⟨he, hΦ, hbd, ?_⟩
  intro t ht x
  refine ⟨hp t ht x, _, (observed_speed Φ hΦ t ht).2 x, ?_⟩
  rw [← he t ht]
  exact div_mul_cancel₀ _ (Real.exp_pos _).ne'

end DifferentialGeometry.PDE.RicciFlow
end
