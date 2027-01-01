import CurvaturePairs
import Leading
import IndexTheory.Geometry.AngularNumeratorOne
import IndexTheory.Geometry.AngularFiberPullback

/-! Smooth angular and Euler forms. All alternations in the underlying
library are averages, so we multiply by the factorial of the form degree
and divide by 2 for each two-form. The projection derivative and the
vertical derivative are those of IndexTheory.Geometry.AngularNumeratorOne. -/

set_option maxHeartbeats 1400000
open Bundle Manifold DifferentialGeometry Module
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators

noncomputable section

namespace IndexTheory.EvenRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

private def projectionDifferential (g : SmoothRiemannianMetric I M) :
    ContMDiffSection SModel (SFiber →L[ℝ] E) ∞
      (fun p : MetricUnitTangent g => TangentSpace SModel p →L[ℝ]
        ((projection g) *ᵖ (TangentSpace I : M → Type _)) p) := by
  refine ⟨mfderiv SModel I (projection g), ?_⟩
  have hπ := (projection g).contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  have h : ContMDiff (SModel).tangent ((SModel).prod 𝓘(ℝ, E)) ∞
      (fun z : TangentBundle SModel (MetricUnitTangent g) =>
        (⟨z.proj, mfderiv SModel I (projection g) z.proj z.2⟩ : TotalSpace E
          ((projection g) *ᵖ (TangentSpace I : M → Type _)))) := by
    intro z
    apply contMDiffAt_totalSpace.mpr
    exact ⟨contMDiffAt_proj _, (contMDiffAt_totalSpace.mp (hπ z)).2⟩
  exact h.clm_bundle_of_map


variable {n : ℕ}

/-- The normalized Pfaffian in rank 2m. The total curvature contraction starts
at slot 0. The hypothesis d=2m is imposed in the theorems using this form. -/
def euler {d : ℕ} [NeZero d] (m : ℕ) (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d) :
    DifferentialForm I M d :=
  (coefficient m m * ((d.factorial : ℝ) / 2^m)) •
    MultilinearSection.alternatization (pairedVolume g o 0 m)

/-- In the angular contraction slot zero holds u, the next 2k slots
carry projection derivatives and the remaining slots carry ∇u. -/
def angularTensor (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) :
    MultilinearSection ℝ SFiber SModel (TangentSpace SModel : MetricUnitTangent g → Type _) ∞ n :=
  MultilinearSection.contractionAlongLinearMaps (projection g) (tautologicalSection g)
    (fun i : Fin n => if i.val < 2*k then projectionDifferential g else tautologicalCovariantDerivative g)
    (pairedVolume g o 1 k)

def numerator (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) : DifferentialForm SModel (MetricUnitTangent g) n :=
  ((n.factorial : ℝ) / 2^k) • (angularTensor k g o).alternatization

/-- Chern's polynomial on the unit tangent bundle in rank n+1=2m. -/
def angular (m : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) : DifferentialForm SModel (MetricUnitTangent g) n :=
  ∑ k ∈ Finset.range m, coefficient m k • numerator k g o

theorem numerator_zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) :
    numerator 0 g o = AngularForm.leadingNumerator g o := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; exact Nat.succ_pos _)
  let α := DifferentialForm.contractionAlongLinearMap
    (projection g) (tautologicalSection g) (tautologicalCovariantDerivative g)
    (metricVolumeForm g o)
  have ht : angularTensor 0 g o = AlternatingSection.toMultilinearSection α := by
    apply ContMDiffSection.ext
    intro p
    apply ContinuousMultilinearMap.ext
    intro X
    simp only [angularTensor, pairedVolume, mul_zero, Nat.not_lt_zero, ↓reduceIte]
    rfl
  rw [numerator, ht, MultilinearSection.alternatization_toMultilinearSection, pow_zero, div_one]
  rfl

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩
/-- Every term containing curvature vanishes on vertical arguments. -/
theorem numerator_vertical [NeZero n] {k : ℕ} (hk : 0 < k) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    DifferentialForm.pullback (fiberParametrizationOfBasis g x b hb)
      (fiberParametrizationOfBasis g x b hb).contMDiff (numerator k g o) = 0 := by
  let f := fiberParametrizationOfBasis g x b hb
  have hπ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) (X : TangentSpace (𝓡 n) v) :
      mfderiv SModel I (projection g) (f v) (mfderiv (𝓡 n) SModel f v X) = 0 := by
    have h := mfderiv_comp_apply v
      ((projection g).contMDiff.mdifferentiable (by simp) _)
      (f.contMDiff.mdifferentiable (by simp) v) X
    have hc : (projection g) ∘ f = fun _ => x := rfl
    rw [hc, mfderiv_const, zero_apply] at h
    exact h.symm
  apply ContMDiffSection.ext
  intro v
  apply ContinuousAlternatingMap.ext
  intro X
  let D := mfderiv (𝓡 n) SModel f v

  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hz (Y : Fin n → TangentSpace (𝓡 n) v) :
      angularTensor k g o (f v) (fun i => D (Y i)) = 0 := by
    let a : Fin n := ⟨0,hn⟩
    change pairedVolume g o 1 k x
      (Matrix.vecCons (vec (f v)) (fun i : Fin n =>
        (if i.val < 2*k then projectionDifferential g else tautologicalCovariantDerivative g)
          (f v) (D (Y i)))) = 0
    apply ContinuousMultilinearMap.map_coord_zero _ a.succ
    change (if a.val < 2*k then projectionDifferential g else tautologicalCovariantDerivative g)
      (f v) (D (Y a)) = 0
    rw [ite_eq_left (show a.val < 2*k by dsimp [a]; omega)]
    exact hπ v (Y a)
  change ((n.factorial : ℝ) / 2^k) * ContinuousMultilinearMap.alternatizationCLM
    (angularTensor k g o (f v)) (fun i => D (X i)) = 0
  simp only [ContinuousMultilinearMap.alternatizationCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  suffices ∀ σ : Equiv.Perm (Fin n), angularTensor k g o (f v)
      ((fun i => D (X i)) ∘ σ) = 0 by simp [this]
  exact fun σ => hz (X ∘ σ)

/-- Exactly the normalized radial form on every positive orthonormal fiber. -/
theorem angular_fiber [NeZero n] {m : ℕ} (hd : n+1 = 2*m) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (x : M)
    (b : Basis (Fin (n+1)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : b.orientation = o.orientation x) :
    DifferentialForm.pullback (fiberParametrizationOfBasis g x b hb)
      (fiberParametrizationOfBasis g x b hb).contMDiff (angular m g o) =
      (1 / sphereArea n) • DifferentialForm.pullback
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
        contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet) := by
  let f := fiberParametrizationOfBasis g x b hb
  let F := DifferentialForm.pullbackLinearMap f f.contMDiff n
  change F (angular m g o) = _
  rw [angular, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (show 0 < m by omega))]
  · rw [map_smul, numerator_zero]
    have ha := AngularForm.leadingNumerator_fiberParametrizationOfBasis g o x b hb ho
    change F (AngularForm.leadingNumerator g o) = _ at ha
    rw [ha, smul_smul, coefficient_sphere hd]
  · intro k _ hk
    rw [map_smul]
    have hz : F (numerator k g o) = 0 := numerator_vertical (Nat.pos_of_ne_zero hk) g o x b hb
    rw [hz, smul_zero]

end IndexTheory.EvenRank
