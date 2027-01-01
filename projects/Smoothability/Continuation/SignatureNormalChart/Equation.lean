import Continuation.SignatureGeodesicComparison.All

/-! The original chart geodesic equation follows from actual native geodesic flow. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartLocalCurve (γ : ℝ → M) (t : ℝ) : ℝ → E :=
  fun s => extChartAt I (γ t) (γ s)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp] lemma chartLocalCurve_def (γ : ℝ → M) (t s : ℝ) :
    chartLocalCurve (I := I) γ t s = extChartAt I (γ t) (γ s) := rfl

def HasGeodesicEquationAt (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (t : ℝ) : Prop :=
  ∃ v a : E,
    HasDerivAt (chartLocalCurve (I := I) γ t) v t ∧
    (∀ᶠ s in nhds t, HasDerivAt (chartLocalCurve (I := I) γ t)
        (deriv (chartLocalCurve (I := I) γ t) s) s) ∧
    HasDerivAt (fun s => deriv (chartLocalCurve (I := I) γ t) s) a t ∧
    a + chartChristoffelContraction (I := I) g (γ t) v v
        (extChartAt I (γ t) (γ t)) = 0

/-- An actual native geodesic satisfies the original ordinary-derivative chart equation. -/
theorem hasGeodesicEquationAt_of_native [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {J : Set ℝ}
    (ho : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (hγ : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      TauCeti.Manifold.IsGeodesicCurveOn I γ J) : HasGeodesicEquationAt g γ t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnhds := ho.mem_nhds ht
  let c : ℝ → E := extChartAt I (γ t) ∘ γ
  have hc : ContDiffAt ℝ 2 c t :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_iff_target.mp ((hγ.contMDiffOn t ht).contMDiffAt hnhds)).2)
  have hderiv : (derivWithin c J) =ᶠ[𝓝 t] deriv c := by
    filter_upwards [hnhds] with s hs
    exact derivWithin_of_mem_nhds (ho.mem_nhds hs)
  have hsecond : derivWithin (derivWithin c J) J t = deriv (deriv c) t := by
    rw [derivWithin_of_mem_nhds hnhds, hderiv.deriv_eq]
  have heq := (TauCeti.Manifold.isGeodesicCurveOn_iff_chart ho.uniqueDiffOn).mp hγ |>.2 t ht
  change derivWithin (derivWithin c J) J t + _ = 0 at heq
  rw [hsecond, derivWithin_of_mem_nhds hnhds,
    christoffelMap_LeviCivita_at_center g (γ t)
      (by rw [(isOpen_extChartAt_target (γ t)).interior_eq]
          exact mem_extChartAt_target (γ t))] at heq
  refine ⟨deriv c t, deriv (deriv c) t, ?_, ?_, ?_, heq⟩
  · exact (hc.differentiableAt (by norm_num)).hasDerivAt
  · filter_upwards [hc.eventually (by norm_num)] with s hs
    exact (hs.differentiableAt (by norm_num)).hasDerivAt
  · exact (hc.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      (by norm_num) |>.hasDerivAt

end DifferentialGeometry.Geometry.Riemannian.Geodesic
