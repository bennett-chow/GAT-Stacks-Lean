import SpinCIndex.evidence.ProPublishedEnergySpacesConsumer
import SpinCIndex.evidence.ProPublishedH1ResolventConsumer
import SpinCIndex.evidence.ProPublishedH1IndexConsumer
import SpinCIndex.evidence.ProWeakPairingFromDomainsConsumer
import SpinCIndex.evidence.ProPublishedWeakDomainPairConsumer


/-! Pair the positive-rate weak eigenspaces of the original spinor H1
Dirac operators. Transparent domain names retain the unchanged Pro objects. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedWeakEnergyPairingConsumer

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

open ProPublishedWeakDomainPairConsumer

/-- The actual first Dirac differential pairs both positive-rate weak
energy eigenspaces, retaining both original first-order equations. -/
theorem actualPositiveRatePairing {r : ℝ} (hr : 0 < r) :
    ∃ e : weakEnergyEigenspace ip Dp r ≃ₗ[ℂ] weakEnergyEigenspace im Dn r,
      ∀ u : weakEnergyEigenspace ip Dp r,
        im (e u).val = Dp u.val ∧ Dn (e u).val = (r : ℂ) • ip u.val := by
  have h := ProWeakPairingFromDomainsConsumer.exists_weakEnergyDirac_linearEquiv_of_domain_pairs
    ip im Dp Dn r hr.ne'
  have h := h (actualPositiveWeak_dirac_pair g q hm hq β ρ a b ha hb r)
    (actualNegativeWeak_dirac_pair g q hm hq β ρ a b ha hb r)
  have h := h (actualH1_green g q hm hq β ρ a b ha hb)
  have hi := inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha (positiveBundleSupport ρ b hb)
  have hj := inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha (negativeBundleSupport ρ b hb)
  have h := h hi
  exact h hj

/-- Equality of the genuine complex dimensions of opposite positive weak
energy eigenspaces, at the original squared-operator eigenvalue. -/
theorem actualPositiveRate_finrank {r : ℝ} (hr : 0 < r) :
    Module.finrank ℂ (weakEnergyEigenspace ip Dp r) =
      Module.finrank ℂ (weakEnergyEigenspace im Dn r) := by
  obtain ⟨e, _⟩ := actualPositiveRatePairing g q hm hq β ρ a b ha hb hr
  exact e.finrank_eq

#check @actualPositiveRatePairing
#print axioms actualPositiveRatePairing
#check @actualPositiveRate_finrank
#print axioms actualPositiveRate_finrank
end IndexTheory.SpinCIndex.ProPublishedWeakEnergyPairingConsumer
