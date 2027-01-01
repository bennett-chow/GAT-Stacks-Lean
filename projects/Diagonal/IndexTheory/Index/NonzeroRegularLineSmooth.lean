import IndexTheory.Index.PhysicalNonzeroOrbitLocus
import IndexTheory.Index.PhysicalLineInclusionTransition
import IndexTheory.Index.NativeAtlasTransportSmooth
import IndexTheory.Index.RegularOpenLineTransition
import IndexTheory.Index.CircleLineSmoothBundle

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.NonzeroRegularLineSmooth
open Set Topology OrbitPrincipalFiber
open scoped ContDiff Manifold
open RegularFiberQuotientPatch IrreducibleQuotientManifold
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}
  [act : MulAction Circle (equationFiber f g η)]
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
    x ∈ equationFiber f g η)
  (ha : ∀ (z : Circle) (x : equationFiber f g η),
    (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (k : ℤ) (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q)

/-- The original phase atlas gives an actual smooth atlas on the quotient of
the literal nonzero equation subset, via its exact open-locus identification. -/
abbrev manifold :=
  let S := equationFiber f g η
  let := PhysicalNonzeroOrbitLocus.action S u hS
  let hc := RetainedPhysicalQuotient.continuous_actual_action S u act ha
  let e : QuotientBase (X := PhysicalNonzeroOrbitLocus.nonzero S u) ≃ₜ
      openLocus (u := u) act hc := PhysicalNonzeroOrbitLocus.quotientHomeomorph S u hS ha
  NativeAtlasTransport.isManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))
    (chartedSpace act hc k w) (isManifold hS act hc ha k w) e.symm

/-- Every full functional transition of the actual nonzero associated line is
smooth for that same transported original phase atlas. -/
theorem transition_contMDiffOn (l m : E →L[ℂ] ℂ) :
    let S := equationFiber f g η
    let T := PhysicalNonzeroOrbitLocus.nonzero S u
    let := PhysicalNonzeroOrbitLocus.action S u hS
    let hc := RetainedPhysicalQuotient.continuous_actual_action S u act ha
    let e : QuotientBase (X := T) ≃ₜ openLocus (u := u) act hc :=
      PhysicalNonzeroOrbitLocus.quotientHomeomorph S u hS ha
    let := NativeAtlasTransport.chartedSpace (chartedSpace act hc k w) e.symm
    ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat)) 𝓘(ℝ,ℂ) ∞
      (fun q => ((CircleCoordinateBundle.transition
        (PhysicalPrincipalBundle.coordinate T u) l m q : Circle) : ℂ))
      (CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T u) l ∩
        CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T u) m) := by
  dsimp only
  let S := equationFiber f g η
  let T := PhysicalNonzeroOrbitLocus.nonzero S u
  let := PhysicalNonzeroOrbitLocus.action S u hS
  let hc := RetainedPhysicalQuotient.continuous_actual_action S u act ha
  let e : QuotientBase (X := T) ≃ₜ openLocus (u := u) act hc :=
    PhysicalNonzeroOrbitLocus.quotientHomeomorph S u hS ha
  let := chartedSpace act hc k w
  let := NativeAtlasTransport.chartedSpace (chartedSpace act hc k w) e.symm
  have he : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))
      𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat)) ∞ e :=
    NativeAtlasTransportSmooth.inverse_contMDiff _ e.symm
  have hd (n : E →L[ℂ] ℂ) (q : QuotientBase (X := T)) :
      (e q).val ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) n ↔
        q ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T u) n :=
    PhysicalLineInclusionTransition.chartDomain_map_iff T S u (fun _ _ => rfl) ha
      (PhysicalNonzeroOrbitLocus.inclusion S u) (fun _ => rfl)
      (PhysicalNonzeroOrbitLocus.inclusion_equivariant S u hS ha) n q
  have hmapped : MapsTo e
      (CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T u) l ∩
        CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T u) m)
      (Subtype.val ⁻¹' (CircleCoordinatePrincipal.chartDomain
        (PhysicalPrincipalBundle.coordinate S u) l ∩
        CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) m)) :=
    fun q hq => ⟨(hd l q).mpr hq.1,(hd m q).mpr hq.2⟩
  have hs := (RegularOpenLineTransition.transition_contMDiffOn hS ha k w l m).comp
    he.contMDiffOn hmapped
  apply hs.congr
  intro q hq
  exact (PhysicalLineInclusionTransition.transition_map T S u (fun _ _ => rfl) ha
    (PhysicalNonzeroOrbitLocus.inclusion S u) (fun _ => rfl)
    (PhysicalNonzeroOrbitLocus.inclusion_equivariant S u hS ha) l m q hq.1 hq.2).symm

/-- The native weight-one associated complex line on the literal nonzero
equation quotient has the genuine smooth vector-bundle mixin, retaining its
original fiber carrier and topology. Its cocycle smoothness is proved above. -/
abbrev smoothLine :=
  let S := equationFiber f g η
  let T := PhysicalNonzeroOrbitLocus.nonzero S u
  let aT := PhysicalNonzeroOrbitLocus.action S u hS
  let := aT
  let := RetainedPhysicalQuotient.continuous_actual_action T u aT (fun _ _ => rfl)
  let hc := RetainedPhysicalQuotient.continuous_actual_action S u act ha
  let e : QuotientBase (X := T) ≃ₜ openLocus (u := u) act hc :=
    PhysicalNonzeroOrbitLocus.quotientHomeomorph S u hS ha
  let := NativeAtlasTransport.chartedSpace (chartedSpace act hc k w) e.symm
  CircleLineSmoothBundle.contMDiffVectorBundle
    (PhysicalPrincipalBundle.coordinate T u)
    (PhysicalPrincipalBundle.coordinate_equivariant T u (fun _ _ => rfl))
    (PhysicalPrincipalBundle.coordinate_cover T u (fun x => x.property.2))
    𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))
    (transition_contMDiffOn hS ha k w)

end IndexTheory.Index.NonzeroRegularLineSmooth
#lint- only unusedArguments simpNF synTaut
