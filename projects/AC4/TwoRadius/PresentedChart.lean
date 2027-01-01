import TwoRadius.GeometricReduction
import TwoRadius.BoltGerm
import TwoRadius.RoundLine

open Bundle Filter Set Topology
open scoped Manifold ContDiff
noncomputable section
namespace TwoRadius.Orbit
open TwoRadius.Frame

variable {M : Type*}

/-- Orbit-interval presentations for a diagonal chart. The sphere alternatives
keep the collapsing axis and its actual normal-slice weight. The squared
generators and action can supply the germ via `PlaneMetric.boltGerm_of_action`. -/
inductive SliceRange (U : Set M) (s : M → ℝ) (a b c f : ℝ → ℝ) : Prop
  | line (covers : ∀ t, t ∈ s '' U)
  | point (covers : Ioi 0 ⊆ s '' U) (zero : a 0=0 ∧ b 0=0 ∧ c 0=0)
      (round : 0<deriv a 0 ∧ deriv a 0=deriv b 0 ∧ deriv a 0=deriv c 0)
  | sphereA (covers : Ioi 0 ⊆ s '' U) {n : ℕ} (disk : BoltGerm b a f n) (tangent : b 0=c 0)
  | sphereB (covers : Ioi 0 ⊆ s '' U) {n : ℕ} (disk : BoltGerm a b f n) (tangent : a 0=c 0)
  | sphereC (covers : Ioi 0 ⊆ s '' U) {n : ℕ} (disk : BoltGerm a c f n) (tangent : a 0=b 0)

variable {U : Set M} {s : M → ℝ} {a b c f : ℝ → ℝ}

theorem SliceRange.chartRange (h : SliceRange U s a b c f) : ChartRange U s a b c := by
  cases h with
  | line cover => exact .line cover
  | point cover z slopes => exact .ray cover (.point z slopes)
  | sphereA cover disk tang => exact .ray cover (.sphereA disk.endpoint.2 ⟨disk.endpoint.1,tang⟩)
  | sphereB cover disk tang => exact .ray cover (.sphereB disk.endpoint.2 ⟨disk.endpoint.1,tang⟩)
  | sphereC cover disk tang => exact .ray cover (.sphereC disk.endpoint.2 ⟨disk.endpoint.1,tang⟩)

theorem SliceRange.short_disk (h : SliceRange U s a b c f)
    (positive : ∀ p∈U, 0<c (s p)) (ha : 0<a 0) (hc : c 0=0) : ∃ n, BoltGerm a c f n := by
  cases h with
  | line cover =>
    obtain ⟨p,hp,hz⟩ := cover 0
    exact False.elim ((positive p hp).ne' (hz ▸ hc))
  | point _ z _ => exact False.elim (ha.ne' z.1)
  | sphereA _ disk _ => exact False.elim (ha.ne' disk.endpoint.2)
  | sphereB _ _ tang => exact False.elim (ha.ne' (tang.trans hc))
  | sphereC _ disk _ => exact ⟨_,disk⟩

theorem PrincipalDomain.on_positive (d : PrincipalDomain a b c f) {t : ℝ} (ht : 0<t) :
    0<a t ∧ 0<b t ∧ 0<c t ∧ SolitonOnRay a b c f t := by
  cases d with
  | line pos sol => exact ⟨(pos t).1,(pos t).2.1,(pos t).2.2,sol t⟩
  | ray pos sol _ => exact ⟨(pos t ht).1,(pos t ht).2.1,(pos t ht).2.2,sol t ht⟩

/-- The complete diagonal interval with isotropic limiting slopes has the
Gaussian profile. The line alternative is excluded and the finite endpoint
is forced to have zero radius. -/
theorem PrincipalDomain.gaussian_of_round {A : ℝ} {r : ℝ → ℝ} (domain : PrincipalDomain a b c f)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (ea : AxisEnd a A) (eb : AxisEnd b A) (ec : AxisEnd c A)
    (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4))) (ray : CanonicalRay r f) :
    A=1 ∧ ∀ t, 0<t → a t=t ∧ b t=t ∧ c t=t ∧ f t=t^2/4 := by
  cases domain with
  | line pos sol =>
    have axes (s : ℝ) : a s=b s ∧ a s=c s := by
      have h := equal_axes_of_equal_slopes (s := s) sa sb sc sf ea eb ec ef (fun t _ =>
        ⟨(pos t).1,(pos t).2.1,(pos t).2.2,sol t⟩)
      exact ⟨h.1 rfl,h.2 rfl⟩
    have hab := funext fun t => (axes t).1
    have hac := funext fun t => (axes t).2
    subst b; subst c
    exact False.elim (no_round_conical_line sa sf ea ray (fun t => (pos t).1) sol)
  | ray pos sol ep =>
    have axes (s : ℝ) (hs : 0<s) : a s=b s ∧ a s=c s := by
      have h := equal_axes_of_equal_slopes (s := s) sa sb sc sf ea eb ec ef (fun t ht =>
        ⟨(pos t (hs.trans_le ht)).1,(pos t (hs.trans_le ht)).2.1,(pos t (hs.trans_le ht)).2.2,sol t (hs.trans_le ht)⟩)
      exact ⟨h.1 rfl,h.2 rfl⟩
    have at0 {y : ℝ → ℝ} (sy : ContDiff ℝ ∞ y) (eq : ∀ t, 0<t → a t=y t) : a 0=y 0 :=
      tendsto_nhds_unique_of_eventuallyEq
        (sa.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (sy.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventuallyEq_of_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0) eq)
    have z : a 0=0 := by
      cases ep with
      | point h _ => exact h.1
      | sphereA h _ => exact h
      | sphereB h _ => exact (at0 sb (fun t ht => (axes t ht).1)).trans h
      | sphereC h _ => exact (at0 sc (fun t ht => (axes t ht).2)).trans h
    obtain ⟨one,profile⟩ := gaussian_profile_from_point sa sf ea ray (fun t ht => (pos t ht).1)
      (fun t ht => (sol t ht).congr_germs .rfl ((lt_mem_nhds ht).mono fun j h => (axes j h).1.symm)
        ((lt_mem_nhds ht).mono fun j h => (axes j h).2.symm) .rfl) z
    exact ⟨one,fun t ht => ⟨(profile t ht).1,(axes t ht).1.symm.trans (profile t ht).1,
      (axes t ht).2.symm.trans (profile t ht).1,(profile t ht).2⟩⟩

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- For a presented smooth diagonal chart the two cases are exhaustive.
In the round case the cone slope is one, all three radii equal arclength,
the potential is quadratic, and the full Levi-Civita curvature vanishes. In the nonround case the theorem gives the three inputs
to FIK rigidity from the local slice and annular metric. -/
theorem PrincipalPatch.gaussian_or_biaxial_bolt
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
    (A=B ∧ C<A ∧ EqOn a b (Ioi 0) ∧ 0<a 0 ∧ c 0=0 ∧ ∃ n, BoltGerm a c f n ∧
      Equations (boltProfile a c f) ∧ SignedBolt (boltProfile a c f) n ∧ ConicalEnd (boltProfile a c f) A C) := by
  obtain ⟨domain,ea,eb,ec,ef⟩ := patch.diagonal_end_data I interval.chartRange regular positive potential soliton
    ray g₁ g₂ g₃ c₁ c₂ c₃
  obtain ⟨sa,sb,sc,sf⟩ := regular
  rcases lt_or_ge C A with short|round
  · right
    obtain ⟨ab,_,eq,ha,hc,ode⟩ := smooth_group_branch_reduction sa sb sc sf ea eb ec ef ordered short domain
    obtain ⟨n,disk⟩ := interval.short_disk (fun p hp => (positive p hp).2.2) ha hc
    exact ⟨ab,short,eq,ha,hc,n,disk,disk.orbit_data sa sc sf (fun _ ht => (domain.on_positive ht).1)
      (fun _ ht => (domain.on_positive ht).2.2.1) ode ea ec short (ray.potential_limits sf).symm⟩
  · left
    have ab := le_antisymm (round.trans ordered.1) ordered.2
    have ac := le_antisymm round (ordered.1.trans ordered.2)
    subst B
    subst C
    obtain ⟨unit,rad⟩ := domain.gaussian_of_round sa sb sc sf ea eb ec ef ray
    refine ⟨unit,unit,unit,rad,?_⟩
    intro p hp ht
    apply patch.flat_of_euclidean_germs I hp sa sb sc (positive p hp) ht
    · exact (lt_mem_nhds ht).mono fun t h => (rad t h).1
    · exact (lt_mem_nhds ht).mono fun t h => (rad t h).2.1
    · exact (lt_mem_nhds ht).mono fun t h => (rad t h).2.2.1

end Manifold
end TwoRadius.Orbit
