import SpinCIndex.evidence.ProPublishedEnergySpacesConsumer
import SpinCIndex.evidence.ProPublishedH1ResolventConsumer
import SpinCIndex.evidence.ProPublishedH1IndexConsumer
import SpinCIndex.evidence.ProWeakEnergyPairingConsumer


/-! Pair the positive-rate weak eigenspaces of the original spinor H1
Dirac operators. Transparent domain names retain the unchanged Pro objects. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedWeakDomainPairConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open ProPublishedEnergySpacesConsumer
open ProPublishedH1ResolventConsumer ProPublishedH1IndexConsumer ProPublishedH1HeatConsumer

local notation "ip" => positiveInclusion g ρ a b ha hb
local notation "im" => negativeInclusion g ρ a b ha hb
local notation "Dp" => positiveDirac g q hm hq β ρ a b ha hb
local notation "Dn" => negativeDirac g q hm hq β ρ a b ha hb

open WeakDirac4

/-- The actual maximal-domain theorem represents the first Dirac derivative
of an original positive weak eigenvector in the opposite original H1 domain. -/
theorem actualPositiveWeak_dirac_pair (r : ℝ) (u : weakEnergyEigenspace ip Dp r) :
    ∃ v : negativeDomain (C := C) g ρ a b ha hb,
      im v = Dp u.val ∧ Dn v = (r : ℂ) • ip u.val := by
  have hg := PerturbedH1Domain4.mem_perturbed_negative_graph_iff_H1
    (C := C) g q hm hq β ρ a b ha hb (Dp u.val) ((r : ℂ) • ip u.val)
  apply hg.mp
  apply (mem_minusTransposeGraph _ g q hm _ _ _).mpr
  intro s
  have h : inner ℂ (Dp u.val) (Dp (positiveSmoothLift g ρ a b ha hb s)) =
      (r : ℂ) * inner ℂ (ip u.val) (ip (positiveSmoothLift g ρ a b ha hb s)) :=
    u.property (positiveSmoothLift g ρ a b ha hb s)
  rw [positiveDirac_smooth g q hm hq β ρ a b ha hb s,
    positiveInclusion_smooth g ρ a b ha hb s] at h
  have hc := congrArg (starRingEnd ℂ) h
  rw [map_mul, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm] at hc
  rw [inner_smul_right]
  exact hc

/-- The actual maximal-domain theorem represents the first Dirac derivative
of an original negative weak eigenvector in the opposite original H1 domain. -/
theorem actualNegativeWeak_dirac_pair (r : ℝ) (u : weakEnergyEigenspace im Dn r) :
    ∃ v : positiveDomain (C := C) g ρ a b ha hb,
      ip v = Dn u.val ∧ Dp v = (r : ℂ) • im u.val := by
  have hg := PerturbedH1Domain4.mem_perturbed_positive_graph_iff_H1
    (C := C) g q hm hq β ρ a b ha hb (Dn u.val) ((r : ℂ) • im u.val)
  apply hg.mp
  apply (mem_plusTransposeGraph _ g q hm _ _ _).mpr
  intro s
  have h : inner ℂ (Dn u.val) (Dn (negativeSmoothLift g ρ a b ha hb s)) =
      (r : ℂ) * inner ℂ (im u.val) (im (negativeSmoothLift g ρ a b ha hb s)) :=
    u.property (negativeSmoothLift g ρ a b ha hb s)
  rw [negativeDirac_smooth g q hm hq β ρ a b ha hb s,
    negativeInclusion_smooth g ρ a b ha hb s] at h
  have hc := congrArg (starRingEnd ℂ) h
  rw [map_mul, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm] at hc
  rw [inner_smul_right]
  exact hc

#check @actualPositiveWeak_dirac_pair
#print axioms actualPositiveWeak_dirac_pair
#check @actualNegativeWeak_dirac_pair
#print axioms actualNegativeWeak_dirac_pair
end IndexTheory.SpinCIndex.ProPublishedWeakDomainPairConsumer
