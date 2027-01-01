import TwoRadius.PresentedChart
import TwoRadius.OrbitGenerators
import TwoRadius.FIKMetricForm
import TwoRadius.Rigidity

/-! The biaxial radial argument of Sections 3–6 of *Four-dimensional shrinking
Ricci solitons with a locally homogeneous asymptotic link*, from a smooth
singular sphere and differentiated conical limits to the normalized FIK metric. -/

open Filter Topology

namespace TwoRadius.Orbit

/-- On a two-radius orbit satisfying the Section 5 inputs and the differentiated
end bounds, the horizontal radius times its arclength derivative is the vertical
radius at every positive arclength. Both barriers, the two Sturm equations, and
all five endpoint flux limits are consequences of these hypotheses. -/
theorem two_radius_rigidity {g : Profile} {Z : ℝ → ℝ} (orbit : Equations g)
    (inputs : SectionInputs g Z) (bounds : EndControl g) :
    ∀ s : ℝ, 0 < s → g.a s * deriv g.a s = g.b s := by
  have data : BoundaryData g Z := ⟨inputs, bounds.fluxLimits orbit inputs.interior_z⟩
  exact fun _ hs => radius_rigidity orbit data hs

/-- Every Section 5 input, including the regular extension of aa'/b, is obtained
from signed smoothness, the radial soliton equations and the leading AC limits. -/
theorem section_five_from_bolt {g : Profile} {n : ℕ} {A B : ℝ} (o : Equations g)
    (bolt : SignedBolt g n) (ac : ConicalEnd g A B) :
    n = 1 ∧ ∃ Z : ℝ → ℝ, SectionInputs g Z := by
  obtain ⟨U,V,b⟩ := bolt.factors o
  have bounds := ac.controls bolt o
  exact ⟨(b.bolt_bounds o ac.slopes bounds).1, g.regZ U V, b.sectionInputs o ac.slopes bounds⟩

/-- The Kähler radius identity with the Section 5 hypotheses discharged. -/
theorem two_radius_rigidity_from_bolt {g : Profile} {n : ℕ} {A B : ℝ} (o : Equations g)
    (bolt : SignedBolt g n) (ac : ConicalEnd g A B) :
    ∀ s : ℝ, 0 < s → g.a s * deriv g.a s = g.b s := by
  obtain ⟨_,Z,h⟩ := section_five_from_bolt o bolt ac
  exact two_radius_rigidity (Z := Z) o h (ac.controls bolt o)

/-- In the normalization Ric+Hess f=g/2 the squared horizontal bolt radius is
exactly four. This uses the interior rigidity and the derived bolt jet. -/
theorem bolt_radius_exact {g : Profile} {n : ℕ} {A B : ℝ} (o : Equations g)
    (bolt : SignedBolt g n) (ac : ConicalEnd g A B) : g.a 0 ^ 2 = 4 := by
  obtain ⟨_,Z,i⟩ := section_five_from_bolt o bolt ac
  have data : BoundaryData g Z := ⟨i,(ac.controls bolt o).fluxLimits o i.interior_z⟩
  have hh : Z 0 = 1 := tendsto_nhds_unique_of_eventuallyEq
    (i.regular_z.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := (1:ℝ)) (f := nhdsWithin 0 (Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun _ ht => data.ratio_one o ht)
  rw [i.bolt_z,Equations.value_D] at hh
  linarith

/-- Identification on the unit-weight tautological line bundle. The orbit
equations, signed smooth bolt and differentiated AC end determine the full
pairing in the connection splitting, the normalized potential, and the link. -/
theorem fik_identification {g : Profile} {n : ℕ} {A B : ℝ} (o : Equations g)
    (bolt : SignedBolt g n) (ac : ConicalEnd g A B) :
    n=1 ∧ Hopf.metric g=FIK.metric ∧ Hopf.potential g=FIK.potential ∧
      A=Real.sqrt (1/Real.sqrt 2) ∧ B=1/Real.sqrt 2 := by
  have hn := (section_five_from_bolt o bolt ac).1
  subst n
  have k := two_radius_rigidity_from_bolt o bolt ac
  have a0 := bolt_radius_exact o bolt ac
  obtain ⟨hm,hf⟩ := bolt.fik_metric_and_potential o ac k a0
  exact ⟨rfl,hm,hf,bolt.fik_link o ac k a0⟩

section PresentedChart
open Bundle Set TwoRadius.Frame
open scoped Manifold ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- Classification on a presented diagonal chart. On the nonround branch
the original nonnegative-distance profiles give the FIK metric pairing and
potential on the Hopf model, including the zero section. -/
theorem PrincipalPatch.gaussian_or_fik_profile
    {X : Fields I (M := M)} {U : Set M} {s fM : M → ℝ} {a b c f r : ℝ → ℝ}
    (patch : PrincipalPatch I X U s a b c) (interval : SliceRange U s a b c f)
    (regular : ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ f)
    (positive : ∀ p∈U, 0<a (s p) ∧ 0<b (s p) ∧ 0<c (s p))
    (potential : EqOn fM (f ∘ s) U) (soliton : ∀ p∈U, ShrinkerAt I X fM p)
    {H₁ H₂ H₃ : ℝ → ℝ} {A B C : ℝ} (ray : CanonicalRay r f)
    (g₁ : AnnularCoefficient H₁ A) (g₂ : AnnularCoefficient H₂ B) (g₃ : AnnularCoefficient H₃ C)
    (c₁ : (fun t => a t^2) =ᶠ[atTop] H₁ ∘ r) (c₂ : (fun t => b t^2) =ᶠ[atTop] H₂ ∘ r)
    (c₃ : (fun t => c t^2) =ᶠ[atTop] H₃ ∘ r)
    (ordered : C≤B ∧ B≤A) :
    (A=1 ∧ B=1 ∧ C=1 ∧ (∀ t, 0<t → a t=t ∧ b t=t ∧ c t=t ∧ f t=t^2/4) ∧
      ∀ p∈U, 0<s p → ∀ row col slot l, inner ℝ (curvatureVector I X row col slot p) (X l p)=0) ∨
    (A=B ∧ C<A ∧ EqOn a b (Ioi 0) ∧ BoltGerm a c f 1 ∧ (∀ t, 0<t → a t*deriv a t=c t) ∧
      Hopf.metric (ofLengths a c f)=FIK.metric ∧ Hopf.potential (ofLengths a c f)=FIK.potential ∧
      A=Real.sqrt (1/Real.sqrt 2) ∧ C=1/Real.sqrt 2) := by
  rcases patch.gaussian_or_biaxial_bolt I interval regular positive potential soliton
    ray g₁ g₂ g₃ c₁ c₂ c₃ ordered with h|⟨ab,short,eq,_,_,n,disk,o,bolt,ac⟩
  · exact Or.inl h
  obtain ⟨one,hm,hf,ha,hc⟩ := fik_identification o bolt ac
  subst n
  refine Or.inr ⟨ab,short,eq,disk,?_,?_,?_,ha,hc⟩
  · intro t ht
    have k := two_radius_rigidity_from_bolt o bolt ac t ht
    change signedExtension 1 a t * deriv (signedExtension 1 a) t=signedExtension (-1) c t at k
    rwa [signedExtension_nonneg ht.le,(signedExtension_germ ht).deriv_eq,signedExtension_nonneg ht.le] at k
  · apply Eq.trans _ hm
    apply Hopf.orbitMetric_congr <;> intro t ht <;>
      exact congrArg (· ^ 2) (signedExtension_nonneg ht).symm
  · apply Eq.trans _ hf
    funext x
    change f ‖x.2‖-2+2=signedExtension 1 f ‖x.2‖-2+2
    rw [signedExtension_nonneg (norm_nonneg _)]

end
end PresentedChart

end TwoRadius.Orbit
