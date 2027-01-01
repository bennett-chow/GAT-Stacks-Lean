import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.IntegralTopology

/-!
# Actual cap powers and the line-bundle boundary obstruction

Iterating the actual degree-two cap product evaluates the m-th power of a degree-two
class on a degree-2m homology class. This gives the required boundary obstruction
without building a general graded cup-product ring. Identifying the class as c₁
of the extending line bundle and computing the projective-space normalization
remain separate geometric obligations.
-/
noncomputable section
open CategoryTheory
namespace IndexTheory.Donaldson
open DifferentialGeometry.Topology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def homologyDegreeCast {n m : ℕ} (h : n = m) :
    integralSingularHomology n X →ₗ[ℤ] integralSingularHomology m X :=
  (eqToHom (congrArg (fun j => integralSingularHomology j X) h)).hom

private theorem homologyDegreeCast_natural {n m : ℕ} (h : n = m)
    (f : ContinuousMap X Y) (c : integralSingularHomology n X) :
    integralSingularHomologyMap m f (homologyDegreeCast h c) =
      homologyDegreeCast h (integralSingularHomologyMap n f c) := by
  subst m
  rfl

/-- One actual cap by a degree-two class, including the explicit degree equality. -/
def capStepTwo (m : ℕ) (a : IntegralH2 X) :
    integralSingularHomology (2 * (m + 1)) X →ₗ[ℤ] integralSingularHomology (2 * m) X :=
  (integralSingularCohomologyCapProduct 2 (2 * m) a).comp
    (homologyDegreeCast (by omega : 2 * (m + 1) = 2 + 2 * m))

/-- Degree casts preserve the naturality of the SAME cap product. -/
theorem capStepTwo_natural (m : ℕ) (f : ContinuousMap X Y) (a : IntegralH2 Y)
    (c : integralSingularHomology (2 * (m + 1)) X) :
    integralSingularHomologyMap (2 * m) f
      (capStepTwo m (integralSingularCohomologyMap 2 f a) c) =
    capStepTwo m a (integralSingularHomologyMap (2 * (m + 1)) f c) := by
  unfold capStepTwo
  simp only [LinearMap.comp_apply]
  rw [integralSingularCohomologyCapProduct_natural]
  rw [homologyDegreeCast_natural]

/-- Scalar multiplication of the degree-two class scales each actual cap step. -/
theorem capStepTwo_smul (m : ℕ) (z : ℤ) (a : IntegralH2 X)
    (c : integralSingularHomology (2 * (m + 1)) X) :
    capStepTwo m (z • a) c = z • capStepTwo m a c := by
  unfold capStepTwo
  simp only [LinearMap.comp_apply]
  rw [map_zsmul, integer_smul_linearMap_apply]

/-- The actual iterated cap map H₂m → H₀; the zero-th iterate is identity. -/
def iteratedCap (a : IntegralH2 X) (m : ℕ) :
    integralSingularHomology (2 * m) X →ₗ[ℤ] integralSingularHomology 0 X :=
  match m with
  | 0 => LinearMap.id
  | m + 1 => (iteratedCap a m).comp (capStepTwo m a)

@[simp] theorem iteratedCap_zero (a : IntegralH2 X) : iteratedCap a 0 = LinearMap.id := rfl

@[simp] theorem iteratedCap_succ (a : IntegralH2 X) (m : ℕ)
    (c : integralSingularHomology (2 * (m + 1)) X) :
    iteratedCap a (m + 1) c = iteratedCap a m (capStepTwo m a c) := rfl

/-- Iterated cap is natural for actual continuous maps. -/
theorem iteratedCap_natural (m : ℕ) (f : ContinuousMap X Y) (a : IntegralH2 Y)
    (c : integralSingularHomology (2 * m) X) :
    integralSingularHomologyMap 0 f
      (iteratedCap (integralSingularCohomologyMap 2 f a) m c) =
    iteratedCap a m (integralSingularHomologyMap (2 * m) f c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedCap_succ, iteratedCap_succ, ih, capStepTwo_natural]

/-- The integer scaling law includes both choices of Hopf-line sign. -/
theorem iteratedCap_smul (m : ℕ) (z : ℤ) (a : IntegralH2 X)
    (c : integralSingularHomology (2 * m) X) :
    iteratedCap (z • a) m c = z ^ m • iteratedCap a m c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedCap_succ, capStepTwo_smul, map_zsmul, ih]
    rw [smul_smul, pow_succ', iteratedCap_succ]

/-- Normalized integer evaluation of the m-th cap power of one actual H² class. -/
def capPowerEvaluation (m : ℕ) (a : IntegralH2 X) :
    integralSingularHomology (2 * m) X →ₗ[ℤ] ℤ :=
  integralZeroAugmentation.comp (iteratedCap a m)

@[simp] theorem capPowerEvaluation_zero (a : IntegralH2 X)
    (c : integralSingularHomology 0 X) :
    capPowerEvaluation 0 a c = integralZeroAugmentation c := rfl

/-- The first power is the existing normalized cap evaluation. -/
@[simp] theorem capPowerEvaluation_one (a : IntegralH2 X)
    (c : integralSingularHomology 2 X) :
    capPowerEvaluation 1 a c = capEvaluation 2 a c := rfl

/-- The square uses precisely the existing four-dimensional intersection form. -/
@[simp] theorem capPowerEvaluation_two (a : IntegralH2 X)
    (u : integralSingularHomology 4 X) :
    capPowerEvaluation 2 a u = intersectionForm u a a := rfl

/-- The exponent-zero case has the normalized value one on an actual positive vertex. -/
theorem capPowerEvaluation_zero_vertex (a : IntegralH2 X) (x : X) :
    capPowerEvaluation 0 a (integralZeroChainClass (integralVertexChain x)) = 1 :=
  integralZeroAugmentation_vertex x

/-- Scaling the actual H² class scales its normalized m-th evaluation by z^m. -/
theorem capPowerEvaluation_smul (m : ℕ) (z : ℤ) (a : IntegralH2 X)
    (c : integralSingularHomology (2 * m) X) :
    capPowerEvaluation m (z • a) c = z ^ m * capPowerEvaluation m a c := by
  unfold capPowerEvaluation
  simp only [LinearMap.comp_apply]
  rw [iteratedCap_smul, map_zsmul, zsmul_eq_mul]
  simp

/-- Replacing a Hopf generator by its negative preserves nonzero evaluation. -/
theorem capPowerEvaluation_neg_ne_zero_iff (m : ℕ) (a : IntegralH2 X)
    (c : integralSingularHomology (2 * m) X) :
    capPowerEvaluation m (-a) c ≠ 0 ↔ capPowerEvaluation m a c ≠ 0 := by
  simpa using (show capPowerEvaluation m ((-1 : ℤ) • a) c ≠ 0 ↔
    capPowerEvaluation m a c ≠ 0 by
      rw [capPowerEvaluation_smul, mul_ne_zero_iff]
      simp)

/-- The normalized cap-power evaluation commutes with actual pullback and pushforward. -/
theorem capPowerEvaluation_natural (m : ℕ) (f : ContinuousMap X Y) (a : IntegralH2 Y)
    (c : integralSingularHomology (2 * m) X) :
    capPowerEvaluation m (integralSingularCohomologyMap 2 f a) c =
    capPowerEvaluation m a (integralSingularHomologyMap (2 * m) f c) := by
  change integralZeroAugmentation (iteratedCap _ m c) = _
  have h := LinearMap.congr_fun (integralZeroAugmentation_natural f) (iteratedCap (integralSingularCohomologyMap 2 f a) m c)
  simp only [LinearMap.comp_apply] at h
  rw [← h, iteratedCap_natural]
  rfl

/-- Every extending degree-two class has zero power evaluation on an actual
relative connecting class. The exponent-zero case is included. -/
theorem capPowerEvaluation_connecting_eq_zero (m : ℕ) (A : Set X)
    (a : IntegralH2 X) (w : integralRelativeHomology (2 * m + 1) A) :
    capPowerEvaluation m (integralSingularCohomologyMap 2 (singularSubspaceInclusion A) a)
      (integralRelativeConnecting (2 * m) A w) = 0 := by
  rw [capPowerEvaluation_natural, inclusion_connecting_eq_zero, map_zero]

/-- The precise algebraic-topological contradiction after the actual geometric
boundary class and the projective line-bundle normalization have been proved. -/
theorem no_extension_of_nonzero_capPowerEvaluation (m : ℕ) (A : Set X)
    (a : IntegralH2 X) (c : integralSingularHomology (2 * m) A)
    (hboundary : ∃ w : integralRelativeHomology (2 * m + 1) A,
      integralRelativeConnecting (2 * m) A w = c)
    (hne : capPowerEvaluation m
      (integralSingularCohomologyMap 2 (singularSubspaceInclusion A) a) c ≠ 0) : False := by
  obtain ⟨w, rfl⟩ := hboundary
  exact hne (capPowerEvaluation_connecting_eq_zero m A a w)

end IndexTheory.Donaldson
