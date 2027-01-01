import IndexTheory.Geometry.AngularRadialUniformConvergence4
import IndexTheory.Geometry.MetricCoefficientJointJets
import IndexTheory.Geometry.ConstantMetricCoefficientJet

/-! # Uniform convergence of actual radial angular pullbacks -/
noncomputable section
open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Analysis
namespace IndexTheory.AngularForm
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

local notation "Jet" => (E →L[ℝ] E →L[ℝ] ℝ) ×
  (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × MatJet E (finrank ℝ E)
local notation "Parameters" => Jet × (E × (Fin 3 → E))

private local instance : NormedAddCommGroup (E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))

private local instance : NormedSpace ℝ (E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))

private local instance : NormedAddCommGroup (MatJet E (finrank ℝ E)) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ (MatJet E (finrank ℝ E)) := Prod.normedSpace

private local instance : NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × MatJet E (finrank ℝ E)) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ ((E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × MatJet E (finrank ℝ E)) := Prod.normedSpace

private local instance : NormedAddCommGroup (Jet) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ (Jet) := Prod.normedSpace

private local instance : NormedAddCommGroup (Parameters) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ (Parameters) := Prod.normedSpace

variable {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]

/-- On a compact smooth source, C² convergence of the actual ambient metric
coefficients to a constant metric gives uniform convergence of the actual
normalized radial angular pullbacks on ambient-unit tangent triples. -/
theorem uniform_normalizedRadial_pullback_of_metricCoefficient_twoJet_tendsto
    [CompactSpace P] {ι : Type*} {l : Filter ι}
    (U : TopologicalSpace.Opens E) (g : ι → SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (B₀ : E →L[ℝ] E →L[ℝ] ℝ) (hconstant : ∀ x : U, g₀.inner x = B₀)
    (o : ManifoldOrientation 𝓘(ℝ,E) U 4) (q : C^∞⟮J,P;𝓘(ℝ,E),U⟯)
    (hne : ∀ p, (q p : E) ≠ 0)
    (hlim : TendstoUniformlyOn
      (fun n x => (metricCoefficientsOnOpen U (g n) x,
        fderiv ℝ (metricCoefficientsOnOpen U (g n)) x,
        fderiv ℝ (fderiv ℝ (metricCoefficientsOnOpen U (g n))) x))
      (fun _ => (B₀,0,0)) l (range (fun p => (q p : E)))) :
    let u := fun n => normalizeAlong (g n) q (fun y => (q y : E))
      (contMDiff_radialFieldAlong_onOpen U q) hne
    let u₀ := normalizeAlong g₀ q (fun y => (q y : E))
      (contMDiff_radialFieldAlong_onOpen U q) hne
    ∀ ε > 0, ∀ᶠ n in l, ∀ p (X : Fin 3 → TangentSpace J p),
      (∀ i, ‖(mfderiv J 𝓘(ℝ,E) q p (X i) : E)‖ ≤ 1) →
      |DifferentialForm.pullback (u n) (u n).contMDiff (four (g n) o) p X -
        DifferentialForm.pullback u₀ u₀.contMDiff (four g₀ o) p X| < ε := by
  classical
  intro u u₀
  cases isEmpty_or_nonempty P with
  | inl h =>
    intro ε hε
    exact Eventually.of_forall fun _ p => isEmptyElim p
  | inr h =>
    let p₀ : P := Classical.choice h
    let b : Basis (Fin 4) ℝ E := (Module.finBasis ℝ E).reindex (finCongr o.dimension_eq)
    let B := fun n => metricCoefficientsOnOpen U (g n)
    let G : ι → E → Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ :=
      fun n x => bilinearComponentMap (chartModelBasis E) (B n x)
    let J₀ : MatJet E (finrank ℝ E) := (bilinearComponentMap (chartModelBasis E) B₀,0,0)
    let K : Set (E × (Fin 3 → E)) :=
      range (fun p => (q p : E)) ×ˢ Metric.closedBall 0 1
    have hK : IsCompact K :=
      (isCompact_range (continuous_subtype_val.comp q.contMDiff.continuous)).prod
        (isCompact_closedBall 0 1)
    have hdet : (Matrix.of (fun i j => B₀ (b i) (b j))).det ≠ 0 := by
      have hp := basisMetricGram_det_pos g₀ (q p₀) b
      rw [hconstant] at hp
      exact ne_of_gt hp
    have hJdet : (Matrix.of J₀.1).det ≠ 0 := by
      have hp := basisMetricGram_det_pos g₀ (q p₀) (chartModelBasis E)
      rw [hconstant] at hp
      exact ne_of_gt hp
    have hpos : ∀ v ∈ K, 0 < B₀ v.1 v.1 := by
      rintro ⟨x,W⟩ ⟨⟨p,rfl⟩,_⟩
      rw [← hconstant (q p)]
      exact g₀.pos (q p) (q p : E) (hne p)
    have hjet := tendstoUniformlyOn_metricCoefficient_jointJets U g B₀
      (s := range (fun p => (q p : E))) (by rintro x ⟨p,rfl⟩; exact (q p).property) hlim
    have hjetK : TendstoUniformlyOn
        (fun (n : ι) (v : E × (Fin 3 → E)) => (B n v.1, fderiv ℝ (B n) v.1,
          (G n v.1, fderiv ℝ (G n) v.1, fderiv ℝ (fderiv ℝ (G n)) v.1)))
        (fun _ => (B₀,0,J₀)) l K := by
      exact (hjet.comp Prod.fst).mono (fun v hv => hv.1)
    have heval := tendstoUniformlyOn_radialBoundaryTwoJetExpression b
      (fun n v => B n v.1) (fun n v => fderiv ℝ (B n) v.1)
      (fun n v => (G n v.1,fderiv ℝ (G n) v.1,fderiv ℝ (fderiv ℝ (G n)) v.1))
      B₀ 0 J₀ Prod.fst Prod.snd hK (fun _ hv => hv) hpos hdet hJdet hjetK
    rw [Metric.tendstoUniformlyOn_iff] at heval
    intro ε hε
    filter_upwards [heval ε hε] with n hn
    intro p X hX
    let W : Fin 3 → E := fun i => mfderiv J 𝓘(ℝ,E) q p (X i)
    have hW : ((q p : E),W) ∈ K := by
      refine ⟨⟨p,rfl⟩,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro i
      exact hX i
    have hv := hn ((q p : E),W) hW
    have hB := metricCoefficientsOnOpen_eventuallyEq_const U g₀ B₀ hconstant (q p)
    let G₀ : E → Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ :=
      fun y => bilinearComponentMap (chartModelBasis E) (metricCoefficientsOnOpen U g₀ y)
    have hG : G₀ =ᶠ[𝓝 (q p : E)] fun _ => bilinearComponentMap (chartModelBasis E) B₀ :=
      hB.mono fun y hy => congrArg (bilinearComponentMap (chartModelBasis E)) hy
    have hB1 : fderiv ℝ (metricCoefficientsOnOpen U g₀) (q p : E) = 0 := by
      simpa using hB.fderiv_eq
    have hG1 : fderiv ℝ G₀ (q p : E) = 0 := by
      calc
        _ = fderiv ℝ (fun _ : E => (bilinearComponentMap (chartModelBasis E) B₀ :
          Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) (q p : E) := hG.fderiv_eq
        _ = 0 := fderiv_const_apply _
    have hG2 : fderiv ℝ (fderiv ℝ G₀) (q p : E) = 0 := by
      have hh := (hG.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
      change fderiv ℝ (fderiv ℝ G₀) (q p : E) =
        fderiv ℝ (fderiv ℝ (fun _ : E => (bilinearComponentMap (chartModelBasis E) B₀ :
          Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))) (q p : E) at hh
      have hz : fderiv ℝ (fun _ : E => (bilinearComponentMap (chartModelBasis E) B₀ :
          Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) = 0 := fderiv_const _
      rw [hz] at hh
      exact hh.trans (fderiv_const_apply (0 : E →L[ℝ]
        (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)))
    dsimp only [u,u₀]
    erw [pullback_normalizedRadial_apply_twoJetExpression U (g n) o q hne p X b,
      pullback_normalizedRadial_apply_twoJetExpression U g₀ o q hne p X b]
    change |(if b.orientation = o.orientation (q p) then (1 : ℝ) else -1) *
      radialBoundaryTwoJetExpression b (B n (q p : E)) (fderiv ℝ (B n) (q p : E))
        (G n (q p : E),fderiv ℝ (G n) (q p : E),fderiv ℝ (fderiv ℝ (G n)) (q p : E))
        (q p : E) W -
      (if b.orientation = o.orientation (q p) then (1 : ℝ) else -1) *
      radialBoundaryTwoJetExpression b (metricCoefficientsOnOpen U g₀ (q p : E))
        (fderiv ℝ (metricCoefficientsOnOpen U g₀) (q p : E))
        (G₀ (q p : E),fderiv ℝ G₀ (q p : E),fderiv ℝ (fderiv ℝ G₀) (q p : E))
        (q p : E) W| < ε
    rw [hB.eq_of_nhds,hB1,hG.eq_of_nhds,hG1,hG2,← mul_sub,abs_mul]
    have hs : |if b.orientation = o.orientation (q p) then (1 : ℝ) else -1| = 1 := by
      split_ifs <;> norm_num
    rw [hs,one_mul]
    rw [Real.dist_eq,abs_sub_comm] at hv
    exact hv

end IndexTheory.AngularForm
