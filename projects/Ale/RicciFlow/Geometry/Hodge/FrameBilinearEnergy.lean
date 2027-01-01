/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameFormEnergy
import DifferentialGeometry.Geometry.Connection.Realization.Embedding
/-!
# Bilinear parallel-frame Gaffney identity with a first-order remainder

The actual normalized alternation/contraction pairing has the scalar metric
Dirichlet principal part. Its integrated remainder is the value of the test
form paired with an explicit first-order bracket/divergence expression in the
unknown. In particular there are no derivatives of the test in that remainder,
no hidden second derivatives of the unknown, and no torsion derivative estimate.

The pointwise Clifford identity is bilinear, and the ordered coefficient slices
retain exactly the form factorial. Integrability is proved on the compact
manifold before the integral identity. These are positive-degree prime operators;
ordinary d/delta correction and completion are subsequent consumers.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.DifferentialForm
open ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Bilinear Clifford cancellation for the actual normalized form metric. -/
theorem normalizedMetric_frame_pairing (g : SmoothRiemannianMetric I M)
    (k : ℕ) (x : M) (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A B : ι → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (normalizedMetric g (k + 2)).inner x
        (∑ i, covectorWedge (g.inner x (e i)) (A i))
        (∑ i, covectorWedge (g.inner x (e i)) (B i)) +
      (normalizedMetric g k).inner x (∑ i, (A i).curryLeft (e i))
        (∑ i, (B i).curryLeft (e i)) =
      ∑ i, (normalizedMetric g (k + 1)).inner x (A i) (B i) +
        ∑ i, ∑ j, ((normalizedMetric g k).inner x
            ((A i).curryLeft (e i)) ((B j).curryLeft (e j)) -
          (normalizedMetric g k).inner x ((A i).curryLeft (e j)) ((B j).curryLeft (e i))) := by
  have hw (i j : ι) : (normalizedMetric g (k + 2)).inner x
      (covectorWedge (g.inner x (e i)) (A i))
      (covectorWedge (g.inner x (e j)) (B j)) =
        (if i = j then 1 else 0) * (normalizedMetric g (k + 1)).inner x (A i) (B j) -
          (normalizedMetric g k).inner x ((A i).curryLeft (e j)) ((B j).curryLeft (e i)) := by
    linarith [normalizedMetric_covectorWedge_curryLeft g k x e he i j (A i) (B j)]
  have hs (l : ℕ) (A B : ι → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
      (normalizedMetric g l).inner x (∑ i, A i) (∑ i, B i) =
        ∑ i, ∑ j, (normalizedMetric g l).inner x (A i) (B j) := by
    rw [_root_.map_sum ((normalizedMetric g l).inner x) A]
    simp only [_root_.sum_apply, _root_.map_sum]
    exact Finset.sum_comm
  rw [hs, hs]
  simp only [hw, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring
end DifferentialGeometry.DifferentialForm
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap
open Integral.Measure Integral.DivergenceTheorem Geometry.Connection.Realization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Actual prime alternation-plus-contraction pairing density. -/
def primeFormPairingDensity (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α β : DifferentialForm I M (k + 1)) (x : M) : ℝ :=
  (normalizedMetric g (k + 2)).inner x (uncurryFin (D.alternating (k + 1) α x))
    (uncurryFin (D.alternating (k + 1) β x)) +
  (normalizedMetric g k).inner x
    (∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))
    (∑ i, (D.alternating (k + 1) β x (X i x)).curryLeft (X i x))

/-- Exact bilinear coefficient formula with its normalized degree factorials. -/
theorem primeFormPairingDensity_eq_coefficients (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α β : DifferentialForm I M (k + 1)) (x : M) :
    primeFormPairingDensity g D X α β x =
      ((k + 1).factorial : ℝ)⁻¹ * ∑ i, ∑ v,
        directionalDerivative (X i) (formCoefficient X α v) x *
          directionalDerivative (X i) (formCoefficient X β v) x +
      (k.factorial : ℝ)⁻¹ * ∑ i, ∑ j, ∑ v : Fin k → ι,
        (directionalDerivative (X i) (formCoefficient X α (Fin.cons i v)) x *
          directionalDerivative (X j) (formCoefficient X β (Fin.cons j v)) x -
        directionalDerivative (X i) (formCoefficient X α (Fin.cons j v)) x *
          directionalDerivative (X j) (formCoefficient X β (Fin.cons i v)) x) := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  have h := normalizedMetric_frame_pairing g k x b hbo
    (fun i => D.alternating (k + 1) α x (X i x))
    (fun i => D.alternating (k + 1) β x (X i x))
  simp only [hb] at h
  unfold primeFormPairingDensity
  rw [uncurryFin_eq_sum_covectorWedge_frame g X hframe horth,
    uncurryFin_eq_sum_covectorWedge_frame g X hframe horth, h]
  simp only [normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD,
    normalizedMetric_insertion_covariant_inner_eq_coefficients g D X hframe horth hD,
    ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]

variable [CompactSpace M]
/-- The actual bilinear prime density is integrable on the compact manifold. -/
theorem integrable_primeFormPairingDensity (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α β : DifferentialForm I M (k + 1)) :
    Integrable (primeFormPairingDensity g D X α β) (riemannianVolumeMeasure I M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g _
    (HasCompactSupport.of_compactSpace _)
  have h : primeFormPairingDensity g D X α β = fun x =>
      ((k + 1).factorial : ℝ)⁻¹ * ∑ i, ∑ v,
        directionalDerivative (X i) (formCoefficient X α v) x *
          directionalDerivative (X i) (formCoefficient X β v) x +
      (k.factorial : ℝ)⁻¹ * ∑ i, ∑ j, ∑ v : Fin k → ι,
        (directionalDerivative (X i) (formCoefficient X α (Fin.cons i v)) x *
          directionalDerivative (X j) (formCoefficient X β (Fin.cons j v)) x -
        directionalDerivative (X i) (formCoefficient X α (Fin.cons j v)) x *
          directionalDerivative (X j) (formCoefficient X β (Fin.cons i v)) x) :=
    funext (primeFormPairingDensity_eq_coefficients g D X hframe horth hD α β)
  rw [h]
  fun_prop

variable [I.Boundaryless]
omit [DecidableEq ι] in
/-- Actual first-order bracket/divergence expression, with no second derivatives. -/
def firstOrderRemainderCoefficient (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : ι → C^∞⟮I, M; ℝ⟯) (j : ι) : C^∞⟮I, M; ℝ⟯ :=
  ∑ i, (directionalDerivative (mlieBracketSection I M (X i) (X j)) (u i) +
    directionalDerivative (X j) (u i) * divergence g (X i) -
    directionalDerivative (X i) (u i) * divergence g (X j))

omit [T2Space M] [CompactSpace M] in
private theorem commutator_smooth
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
    directionalDerivative X (directionalDerivative Y f) -
        directionalDerivative Y (directionalDerivative X f) =
      directionalDerivative (mlieBracketSection I M X Y) f := by
  ext x
  exact directionalDerivative_commutator X Y f x

omit [DecidableEq ι] in
/-- Mixed derivative cancellation moves all test derivatives off the remainder. -/
theorem integralSmooth_mixed_pairing_eq_firstOrder
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u v : ι → C^∞⟮I, M; ℝ⟯) :
    (∑ i, ∑ j, integralSmooth g
      (directionalDerivative (X i) (u i) * directionalDerivative (X j) (v j) -
        directionalDerivative (X i) (u j) * directionalDerivative (X j) (v i))) =
      ∑ j, integralSmooth g (v j * firstOrderRemainderCoefficient g X u j) := by
  simp only [map_sub, Finset.sum_sub_distrib]
  have hswap : (∑ i, ∑ j, integralSmooth g
      (directionalDerivative (X i) (u j) * directionalDerivative (X j) (v i))) =
    ∑ i, ∑ j, integralSmooth g
      (directionalDerivative (X j) (u i) * directionalDerivative (X i) (v j)) :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← map_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [firstOrderRemainderCoefficient, Finset.mul_sum, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (directionalDerivative (X i) (u i)),
    mul_comm (directionalDerivative (X j) (u i)), integralSmooth_cross_derivatives,
    commutator_smooth]
  congr 1
  ring

/-- Actual integrated bilinear prime identity, with an undifferentiated test remainder. -/
theorem integral_primeFormPairingDensity_eq_firstOrder
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α β : DifferentialForm I M (k + 1)) :
    (∫ x, primeFormPairingDensity g D X α β x ∂riemannianVolumeMeasure I M g) =
      ((k + 1).factorial : ℝ)⁻¹ * ∑ i, ∑ v, integralSmooth g
        (directionalDerivative (X i) (formCoefficient X α v) *
          directionalDerivative (X i) (formCoefficient X β v)) +
      (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι, ∑ j, integralSmooth g
        (formCoefficient X β (Fin.cons j v) *
          firstOrderRemainderCoefficient g X (fun i => formCoefficient X α (Fin.cons i v)) j) := by
  let u := formCoefficient X α
  let w := formCoefficient X β
  let A := fun i v => directionalDerivative (X i) (u v)
  let B := fun i v => directionalDerivative (X i) (w v)
  let f : C^∞⟮I, M; ℝ⟯ := ((k + 1).factorial : ℝ)⁻¹ • (∑ i, ∑ v, A i v * B i v) +
    (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι, ∑ i, ∑ j,
      (A i (Fin.cons i v) * B j (Fin.cons j v) - A i (Fin.cons j v) * B j (Fin.cons i v))
  have hf : primeFormPairingDensity g D X α β = f := by
    funext x
    rw [primeFormPairingDensity_eq_coefficients g D X hframe horth hD]
    have hs (F : ι → C^∞⟮I, M; ℝ⟯) :
        (∑ j, F j) x = ∑ j, F j x := _root_.map_sum (ContMDiffMap.evalRingHom x) F Finset.univ
    have hv {l : ℕ} (F : (Fin l → ι) → C^∞⟮I, M; ℝ⟯) :
        (∑ j, F j) x = ∑ j, F j x := _root_.map_sum (ContMDiffMap.evalRingHom x) F Finset.univ
    simp only [f, ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs, hv, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_sub, Pi.sub_apply]
    have hr (F : ι → ι → (Fin k → ι) → ℝ) :
        (∑ i, ∑ j, ∑ v, F i j v) = ∑ v, ∑ i, ∑ j, F i j v := by
      calc
        _ = ∑ i, ∑ v, ∑ j, F i j v :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    congr 2
    exact hr _
  rw [hf]
  change integralSmooth g f = _
  simp only [f, _root_.map_add, _root_.map_smul, _root_.map_sum, smul_eq_mul]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  exact integralSmooth_mixed_pairing_eq_firstOrder g X
    (fun i => u (Fin.cons i v)) (fun i => w (Fin.cons i v))
end DifferentialGeometry.Geometry.Hodge.Frame
