import TwoRadius.InvariantFrame
import TwoRadius.ConeRay
import TwoRadius.OrbitSymmetry
import TwoRadius.ProductOrbit
import TwoRadius.GaussianCover
import TwoRadius.GlobalSymmetry
import TwoRadius.RoundOrbit
import TwoRadius.SliceRepresentation

/-! The passage from geometric orbit charts to the three inputs of the
biaxial rigidity and FIK identification theorems. -/

open Bundle Filter Set Topology
open scoped Manifold ContDiff
noncomputable section
namespace TwoRadius.Orbit
open TwoRadius.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- Range and endpoint data of a principal arclength chart. In the ray
case the singular orbit is outside the open chart. -/
inductive ChartInterval (U : Set M) (s : M → ℝ) (a b c : ℝ → ℝ) : Prop
  | line (covers : ∀ t, t∈s '' U)
      (analytic : AnalyticOnNhd ℝ a univ ∧ AnalyticOnNhd ℝ b univ)
  | ray (covers : Ioi 0 ⊆ s '' U)
      (analytic : AnalyticOnNhd ℝ a (Ioi 0) ∧ AnalyticOnNhd ℝ b (Ioi 0))
      (endpoint : FiniteOrbitEndpoint a b c)

/-- A local end symmetry with isometric differential interchanges two
actual unnormalized tangent fields at equal arclength. The chart and its
image may differ. The represented arclengths must contain a whole tail. -/
def CollarAxisExchange (X : Fields I (M := M)) (U : Set M) (s : M → ℝ) (a b c : ℝ → ℝ) : Prop :=
  ∃ (V : Set M) (φ : M → M), IsOpen V ∧ V ⊆ U ∧ MapsTo φ V U ∧
    (∀ p∈V, MDiffAt φ p ∧ ∀ v : TangentSpace I p, ‖mfderiv I I φ p v‖=‖v‖) ∧
    ∀ᶠ t in atTop, ∃ p∈V, s p=t ∧ s (φ p)=t ∧
      mfderiv I I φ p (invariantFields I X s a b c .i p)=invariantFields I X s a b c .j (φ p)

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)] in
theorem CollarAxisExchange.equal_lengths {X : Fields I (M := M)} {U : Set M} {s : M → ℝ} {a b c : ℝ → ℝ}
    (rot : CollarAxisExchange I X U s a b c) (frame : OrthonormalPatch I X U)
    (positive : ∀ p∈U, 0<a (s p) ∧ 0<b (s p) ∧ 0<c (s p)) : a =ᶠ[atTop] b := by
  obtain ⟨V,φ,_,sub,maps,iso,tail⟩ := rot
  filter_upwards [tail] with t h
  obtain ⟨p,hp,h₁,h₂,swap⟩ := h
  have in₁ := sub hp
  have in₂ := maps hp
  have unit {q : M} (hq : q∈U) (e : Axis) : ‖X e q‖=1 := by
    obtain ⟨B,hB⟩ := frame.basis q hq
    rw [← hB,B.norm_eq_one]
  have h := (iso p hp).2 (invariantFields I X s a b c .i p)
  rw [swap] at h
  change ‖b (s (φ p)) • X .j (φ p)‖=‖a (s p) • X .i p‖ at h
  simp only [norm_smul,Real.norm_eq_abs,unit in₁,unit in₂,mul_one] at h
  rw [abs_of_pos (positive p in₁).1,abs_of_pos (positive (φ p) in₂).2.1,h₁,h₂] at h
  exact h.symm

/-- Arclength and finite isotropy alternatives for a smooth diagonal chart. -/
inductive ChartRange (U : Set M) (s : M → ℝ) (a b c : ℝ → ℝ) : Prop
  | line (covers : ∀ t, t∈s '' U)
  | ray (covers : Ioi 0 ⊆ s '' U) (endpoint : FiniteOrbitEndpoint a b c)

/-- Convert native soliton and annular metric data into the smooth radial
domain, three axis limits, and the leading potential coefficient. -/
theorem PrincipalPatch.diagonal_end_data
    {X : Fields I (M := M)} {U : Set M} {s fM : M → ℝ} {a b c f r : ℝ → ℝ}
    (patch : PrincipalPatch I X U s a b c) (interval : ChartRange U s a b c)
    (regular : ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ f)
    (positive : ∀ p∈U, 0<a (s p) ∧ 0<b (s p) ∧ 0<c (s p))
    (potential : EqOn fM (f ∘ s) U) (soliton : ∀ p∈U, ShrinkerAt I X fM p)
    {H₁ H₂ H₃ : ℝ → ℝ} {A B C : ℝ} (ray : CanonicalRay r f)
    (g₁ : AnnularCoefficient H₁ A) (g₂ : AnnularCoefficient H₂ B) (g₃ : AnnularCoefficient H₃ C)
    (c₁ : (fun t => a t^2) =ᶠ[atTop] H₁ ∘ r) (c₂ : (fun t => b t^2) =ᶠ[atTop] H₂ ∘ r)
    (c₃ : (fun t => c t^2) =ᶠ[atTop] H₃ ∘ r) :
    PrincipalDomain a b c f ∧ AxisEnd a A ∧ AxisEnd b B ∧ AxisEnd c C ∧
      Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)) := by
  obtain ⟨sa,sb,sc,sf⟩ := regular
  have data (t : ℝ) (ht : t∈s '' U) :
      (0<a t ∧ 0<b t ∧ 0<c t) ∧ SolitonOnRay a b c f t := by
    obtain ⟨p,hp,rfl⟩ := ht
    have h := positive p hp
    exact ⟨h,patch.soliton_on_ray I hp sa sb sc sf h.1 h.2.1 h.2.2 potential (soliton p hp)⟩
  have cover : Ioi 0 ⊆ s '' U := by
    cases interval with
    | line h => exact fun t _ => h t
    | ray h _ => exact h
  have h₁ := ray.length_limits g₁ sa (fun t ht => (data t (cover ht)).1.1) c₁
  have h₂ := ray.length_limits g₂ sb (fun t ht => (data t (cover ht)).1.2.1) c₂
  have h₃ := ray.length_limits g₃ sc (fun t ht => (data t (cover ht)).1.2.2) c₃
  have hf := (ray.potential_limits sf).2.add
    ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_div_atTop (2:ℝ))
  rw [add_zero] at hf
  have endF : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)) :=
    hf.congr fun t => by ring
  refine ⟨?_,⟨g₁.positive,h₁.1,h₁.2⟩,⟨g₂.positive,h₂.1,h₂.2⟩,⟨g₃.positive,h₃.1,h₃.2⟩,endF⟩
  cases interval with
  | line h => exact .line (fun t => (data t (h t)).1) (fun t => (data t (h t)).2)
  | ray h ep => exact .ray (fun t ht => (data t (h ht)).1) (fun t ht => (data t (h ht)).2) ep

/-- On the nonround SU(2) branch this theorem starts with a manifold chart
with three potentially different axis functions. It extracts the slopes
from the annular metric, applies the tensor equation and the interval
comparison, and concludes biaxiality and collapse of the short direction. -/
theorem PrincipalPatch.nonround_group_branch
    {X : Fields I (M := M)} {U : Set M} {s fM : M → ℝ} {a b c f r : ℝ → ℝ}
    (patch : PrincipalPatch I X U s a b c) (interval : ChartInterval U s a b c)
    (regular : ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ f)
    (positive : ∀ p∈U, 0<a (s p) ∧ 0<b (s p) ∧ 0<c (s p))
    (potential : EqOn fM (f ∘ s) U) (soliton : ∀ p∈U, ShrinkerAt I X fM p)
    {H₁ H₂ H₃ : ℝ → ℝ} {A B C : ℝ} (ray : CanonicalRay r f)
    (g₁ : AnnularCoefficient H₁ A) (g₂ : AnnularCoefficient H₂ B) (g₃ : AnnularCoefficient H₃ C)
    (c₁ : (fun t => a t^2) =ᶠ[atTop] H₁ ∘ r) (c₂ : (fun t => b t^2) =ᶠ[atTop] H₂ ∘ r)
    (c₃ : (fun t => c t^2) =ᶠ[atTop] H₃ ∘ r)
    (ordered : C≤B ∧ B≤A) (nonround : C<A) (rot : A=B → CollarAxisExchange I X U s a b c) :
    A=B ∧ C<A ∧ EqOn a b (Ioi 0) ∧ 0<a 0 ∧ c 0=0 ∧ ∀ t, 0<t → SolitonOnRay a a c f t := by
  obtain ⟨sa,sb,sc,sf⟩ := regular
  have data (t : ℝ) (ht : t∈s '' U) :
      (0<a t ∧ 0<b t ∧ 0<c t) ∧ SolitonOnRay a b c f t := by
    obtain ⟨p,hp,rfl⟩ := ht
    have h := positive p hp
    exact ⟨h,patch.soliton_on_ray I hp sa sb sc sf h.1 h.2.1 h.2.2 potential (soliton p hp)⟩
  have cover : Ioi 0 ⊆ s '' U := by
    cases interval with
    | line h _ => exact fun t _ => h t
    | ray h _ _ => exact h
  have h₁ := ray.length_limits g₁ sa (fun t ht => (data t (cover ht)).1.1) c₁
  have h₂ := ray.length_limits g₂ sb (fun t ht => (data t (cover ht)).1.2.1) c₂
  have h₃ := ray.length_limits g₃ sc (fun t ht => (data t (cover ht)).1.2.2) c₃
  have hf := (ray.potential_limits sf).2.add
    ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_div_atTop (2:ℝ))
  rw [add_zero] at hf
  have endF : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)) :=
    hf.congr fun t => by ring
  apply group_branch_reduction sa sb sc sf ⟨g₁.positive,h₁.1,h₁.2⟩ ⟨g₂.positive,h₂.1,h₂.2⟩
    ⟨g₃.positive,h₃.1,h₃.2⟩ endF ordered nonround (fun h => (rot h).equal_lengths I patch.toOrthonormalPatch positive)
  cases interval with
  | line h an => exact .line (fun t => (data t (h t)).1) (fun t => (data t (h t)).2) an
  | ray h an ep => exact .ray (fun t ht => (data t (h ht)).1) (fun t ht => (data t (h ht)).2) an ep

namespace SphereSlice

/-- The horizontal and vertical squared metric coefficients on the end are
evaluated on the fixed orbit generators. Every positive distance must occur
in the principal chart. The ODE, all bolt parities and all six end limits
are conclusions. -/
theorem geometric_orbit_data (D : SphereSlice) {n : ℕ} (hn : 0<n)
    {X : Fields I (M := M)} {U : Set M} {s fM : M → ℝ}
    (patch : PrincipalPatch I X U s D.a D.a (D.b n))
    (covers : Ioi 0 ⊆ s '' U) (potential : EqOn fM (D.potential ∘ s) U)
    (soliton : ∀ p∈U, ShrinkerAt I X fM p)
    {r horizontal vertical : ℝ → ℝ} {A B : ℝ}
    (ray : CanonicalRay r D.potential)
    (hor : AnnularCoefficient horizontal A) (ver : AnnularCoefficient vertical B) (short : B<A)
    (hor_metric : (fun t : ℝ => D.h (t:ℂ)) =ᶠ[atTop] horizontal ∘ r)
    (ver_metric : (fun t : ℝ => D.m (t:ℂ) (((n:ℝ)*t) • Complex.I) (((n:ℝ)*t) • Complex.I))
      =ᶠ[atTop] vertical ∘ r) :
    Equations (D.profile n) ∧ SignedBolt (D.profile n) n ∧ ConicalEnd (D.profile n) A B := by
  have pos (t : ℝ) : 0<D.a t := Real.sqrt_pos.mpr (D.h_pos _)
  constructor
  · apply D.equations hn
    intro t ht
    obtain ⟨p,hp,rfl⟩ := covers ht
    exact patch.soliton_on_ray I hp D.a_smooth D.a_smooth (D.b_smooth n) D.potential_smooth
      (pos _) (pos _) (D.b_positive hn ht) potential (soliton p hp)
  · refine ⟨D.signed_bolt hn,?_⟩
    have ha := ray.length_limits hor D.a_smooth (fun t _ => pos t)
      (hor_metric.mono fun t h => (Real.sq_sqrt (D.h_pos (t:ℂ)).le).trans h)
    have hb := ray.length_limits ver (D.b_smooth n) (fun _ ht => D.b_positive hn ht)
      (ver_metric.mono fun t h => (D.orbit_length_sq n t).trans h)
    have hf := ray.potential_limits D.potential_smooth
    exact ⟨ver.positive,short,ha.1,hb.1,ha.2,hb.2,hf.2,hf.1⟩

end SphereSlice
end TwoRadius.Orbit
