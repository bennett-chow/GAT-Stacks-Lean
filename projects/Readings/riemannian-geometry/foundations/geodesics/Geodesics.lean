import DifferentialGeometry.Geometry.Exponential.Radial

/-!
# One velocity lift on the entire maximal geodesic interval

Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342
and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
Turn separate witnesses for attainable times into one integral curve.
Relate time rescaling to the actual domain of the exponential map.
-/

noncomputable section
open Bundle Set Manifold Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold Topology ContDiff

namespace GeodesicLife

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p}
  {s t : ℝ} {J K : Set ℝ}

omit [I.Boundaryless] in
theorem contained {γ : ℝ → M} (ho : IsOpen J) (hc : IsPreconnected J)
    (hz : 0 ∈ J) (h : IsGeodesicOnWithInitial g γ J p v) :
    J ⊆ maximalGeodesicInterval g p v :=
  fun _ ht => ⟨γ,J,ho,hc,hz,ht,h⟩

omit [I.Boundaryless] in
theorem between (hs : s ∈ maximalGeodesicInterval g p v)
    (ht : t ∈ maximalGeodesicInterval g p v) :
    uIcc s t ⊆ maximalGeodesicInterval g p v := by
  obtain ⟨α,A,ha,ca,za,sa,fa⟩ := hs
  obtain ⟨β,B,hb,cb,zb,tb,fb⟩ := ht
  have h := IsPreconnected.union 0 za zb ca cb
  exact (h.ordConnected.uIcc_subset (mem_union_left _ sa) (mem_union_right _ tb)).trans
    (union_subset (contained ha ca za fa) (contained hb cb zb fb))

theorem interval (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    IsOpen (maximalGeodesicInterval g p v) ∧
    IsConnected (maximalGeodesicInterval g p v) := by
  refine ⟨maximalGeodesicInterval_isOpen g p v, ⟨0, zero_mem_maximalGeodesicInterval g p v⟩, ?_⟩
  apply Set.OrdConnected.isPreconnected
  exact ⟨fun _ hs _ ht => Icc_subset_uIcc.trans (between hs ht)⟩

/-- A position and velocity actually reached by a solution from the prescribed data. -/
def Arrives (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (t : ℝ) (q : TangentBundle I M) : Prop :=
  ∃ (f : ℝ → TangentBundle I M) (U : Set ℝ), IsOpen U ∧ IsPreconnected U ∧
    0 ∈ U ∧ t ∈ U ∧ f 0 = ⟨p,v⟩ ∧ f t = q ∧
      IsMIntegralCurveOn f (geodesicVectorField g) U

section Unique

variable [T2Space (TangentBundle I M)]

theorem one_value {q r : TangentBundle I M} (h : Arrives g p v t q)
    (k : Arrives g p v t r) : q = r := by
  obtain ⟨f,A,ha,ca,za,ta,fa,rfl,hf⟩ := h
  obtain ⟨j,B,hb,cb,zb,tb,fb,rfl,hj⟩ := k
  have hc := (ca.ordConnected.inter cb.ordConnected).isPreconnected
  exact integralCurve_eqOn g (ha.inter hb) hc ⟨za,zb⟩ (hf.mono inter_subset_left)
    (hj.mono inter_subset_right) (fa.trans fb.symm) ⟨ta,tb⟩

theorem select_value (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (t : ℝ) : ∃ q : TangentBundle I M, q.proj = maximalGeodesic g p v t ∧
      (t ∈ maximalGeodesicInterval g p v → Arrives g p v t q) := by
  by_cases h : t ∈ maximalGeodesicInterval g p v
  · obtain ⟨γ,U,ho,hc,hz,ht,hγ⟩ := h
    have he := maximalGeodesic_eqOn g ho hc hz hγ ht
    obtain ⟨f,pr,fi,hf⟩ := hγ
    exact ⟨f t,(pr t).trans he.symm,fun _ => ⟨f,U,ho,hc,hz,ht,fi,rfl,hf⟩⟩
  · exact ⟨⟨p,v⟩,(maximalGeodesic_of_not_mem h).symm,fun ht => (h ht).elim⟩

theorem coherent {F f : ℝ → TangentBundle I M}
    (hF : ∀ t ∈ maximalGeodesicInterval g p v, Arrives g p v t (F t))
    (ho : IsOpen J) (hc : IsPreconnected J) (hz : 0 ∈ J)
    (hi : f 0 = ⟨p,v⟩) (hf : IsMIntegralCurveOn f (geodesicVectorField g) J) :
    EqOn F f J := by
  intro t ht
  have hm : t ∈ maximalGeodesicInterval g p v :=
    ⟨fun x => (f x).proj,J,ho,hc,hz,ht,f,fun _ => rfl,hi,hf⟩
  exact one_value (hF t hm) ⟨f,J,ho,hc,hz,ht,hi,rfl,hf⟩

theorem solve {F : ℝ → TangentBundle I M}
    (hF : ∀ t ∈ maximalGeodesicInterval g p v, Arrives g p v t (F t)) :
    IsMIntegralCurveOn F (geodesicVectorField g) (maximalGeodesicInterval g p v) := by
  intro t ht
  obtain ⟨f,U,ho,hc,hz,hu,hi,_,hf⟩ := hF t ht
  have he : F =ᶠ[𝓝 t] f := eventuallyEq_of_mem (ho.mem_nhds hu) (coherent hF ho hc hz hi hf)
  have hd := (hf t hu).hasMFDerivAt (ho.mem_nhds hu)
  rw [he.eq_of_nhds]
  exact (hd.congr_of_eventuallyEq_abuse he).hasMFDerivWithinAt

theorem global_lift (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    IsGeodesicOnWithInitial g (maximalGeodesic g p v) (maximalGeodesicInterval g p v) p v := by
  choose F hproj hr using select_value g p v
  refine ⟨F,hproj,?_,solve hr⟩
  obtain ⟨f,U,_,_,_,_,hi,he,_⟩ := hr 0 (zero_mem_maximalGeodesicInterval g p v)
  exact he.symm.trans hi

theorem unique_base {α β : ℝ → M} (ha : IsOpen J) (ca : IsPreconnected J)
    (za : 0 ∈ J) (fa : IsGeodesicOnWithInitial g α J p v)
    (hb : IsOpen K) (cb : IsPreconnected K) (zb : 0 ∈ K)
    (fb : IsGeodesicOnWithInitial g β K p v) :
    EqOn α β (J ∩ K) := by
  intro t ht
  exact (maximalGeodesic_eqOn g ha ca za fa ht.1).symm.trans
    (maximalGeodesic_eqOn g hb cb zb fb ht.2)

end Unique

theorem scaled_domain (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (a : ℝ) :
    maximalGeodesicInterval g p (a • v) =
      (fun t => a*t) ⁻¹' maximalGeodesicInterval g p v :=
  Set.ext fun _ => mem_maximalGeodesicInterval_smul_iff

theorem rescale [T2Space (TangentBundle I M)] (a : ℝ)
    (ht : t ∈ maximalGeodesicInterval g p (a • v)) :
    a*t ∈ maximalGeodesicInterval g p v ∧
      maximalGeodesic g p (a • v) t = maximalGeodesic g p v (a*t) :=
  ⟨mem_maximalGeodesicInterval_smul_iff.mp ht, maximalGeodesic_smul g p v a t⟩

theorem radius (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → t • v ∈ expDomain g p := by
  obtain ⟨δ,hd,hb⟩ := Metric.isOpen_iff.mp (interval g p v).1 0
    (zero_mem_maximalGeodesicInterval g p v)
  refine ⟨δ,hd,fun t ht => smul_mem_expDomain_iff.mpr (hb ?_)⟩
  simpa [Metric.mem_ball, Real.dist_eq] using ht

theorem ray (hs : s • v ∈ expDomain g p) (ht : t • v ∈ expDomain g p) :
    ∀ r ∈ uIcc s t, r • v ∈ expDomain g p :=
  fun _ hr => smul_mem_expDomain_iff.mpr (between (smul_mem_expDomain_iff.mp hs)
    (smul_mem_expDomain_iff.mp ht) hr)

theorem all_times [T2Space (TangentBundle I M)] :
    (∀ t : ℝ, t • v ∈ expDomain g p) ↔
      ∃ γ : ℝ → M, IsGeodesicOnWithInitial g γ univ p v := by
  constructor
  · intro h
    have he : maximalGeodesicInterval g p v = univ :=
      eq_univ_of_forall fun t => smul_mem_expDomain_iff.mp (h t)
    exact ⟨_,he ▸ global_lift g p v⟩
  · rintro ⟨γ,hγ⟩ t
    exact smul_mem_expDomain_iff.mpr
      (contained isOpen_univ isPreconnected_univ (mem_univ 0) hγ (mem_univ t))

theorem complete_at [T2Space (TangentBundle I M)] :
    expDomain g p = univ ↔
      ∀ w : TangentSpace I p, ∃ γ : ℝ → M, IsGeodesicOnWithInitial g γ univ p w := by
  constructor
  · intro h w
    exact all_times.mp (fun t => h.symm ▸ mem_univ (t • w))
  · intro h
    apply eq_univ_of_forall
    intro w
    simpa only [one_smul] using all_times.mpr (h w) 1

end GeodesicLife
