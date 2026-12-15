import Proyecciones

/-!
# Transmisión de condiciones en las dos ramas de la dicotomía

Se trabaja sobre un árbol de entradas arbitrario. Los índices naturales
de Estado empiezan por cero. Una entrada de X (n+1) anuncia un estado
de grado n+1, representado por un ultrafiltro sobre X n.
-/

noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Proyecciones
universe u
variable {Q B D : Type u} {T : Arbol Q B} {μ : Ultrafilter B}
variable {n i j k : ℕ} {a b : O}

/-- Todas las identidades de las funciones de continuación se pueden
imponer a la vez, con independencia del grado que designe la partida. -/
def coherente (y : X T μ (n+1)) (v : B) : Prop :=
  ∀ i (f : X T μ n → X T μ i) (g : X T μ (n+1) → X T μ (i+1)),
    Ruta T μ f g → (hijo y v).map f = hijo (g y) v

theorem simultanea (y : X T μ (n+1)) : ∀ᶠ v in μ, coherente y v := by
  induction n with
  | zero =>
    apply Eventually.of_forall
    intro v i f g r
    cases r
    exact Ultrafilter.map_id _
  | succ n ih =>
    filter_upwards [ih (proy y),hijo_bajar y] with v u t
    intro i f g r
    cases r with
    | misma => exact Ultrafilter.map_id _
    | paso r =>
      rw [← Ultrafilter.map_map,t]
      exact u _ _ _ r

theorem continua_en_cono (y : X T μ (n+1)) :
    ∀ᶠ v in μ, (hijo y v).toFilter ≤ Filter.comap lugar (T.base (lugar y) v) := by
  have h := Nivel.Entrada.compatible (N:=torre T μ n) y
  filter_upwards [h,(torre T μ n).cono (proy y)] with v e t
  exact e.trans t

theorem proyectar_media {Y : Type u} {N : ℕ} (m : Ultrafilter (X T μ (N+1)))
    (f : X T μ N → Y) :
    m.bind (fun y => (media y).map f) = (m.bind media).map f := by
  apply Ultrafilter.eq_of_le
  intro s h
  exact h

/-- Identidad de medias para una elección especial y cualquier proyección
menor. Se permite además componer con una aplicación al valor final,
como la que fija una terminación de la lista. -/
theorem media_especial
    {f : X T μ n → X T μ (j+1)} {g : X T μ (n+1) → X T μ (j+1+1)}
    (r : Ruta T μ f g) {x : Estado T μ n} (hx : fuerte x a) (ha : 0<a)
    (l : X T μ j → D) :
    (x.map f).bind (fun y => (media y).map l) = x.map (l ∘ proy ∘ f) := by
  rw [proyectar_media]
  have q : (x.map f).bind media = (x.map f).map proy :=
    (torre T μ j).coherencia _ ha (r.conserva hx)
  rw [q,Ultrafilter.map_map,Ultrafilter.map_map]
  rfl

def cuida (y : X T μ (n+1)) (a : O) (A : Set (X T μ n)) : Prop :=
  ∀ᶠ v in μ, coherente y v ∧ fuerte (hijo y v) a ∧ A ∈ hijo y v ∧
      (hijo y v).toFilter ≤ Filter.comap lugar (T.base (lugar y) v)

private theorem guarda (y : X T μ (n+1)) (A : Set (X T μ n))
    (h : (torre T μ n).fuerza y a) (u : A ∈ media y) : cuida y a A := by
  have ret : ∀ᶠ v in μ, A ∈ hijo y v := u
  filter_upwards [simultanea y,h,ret,continua_en_cono y] with v e k m b
  exact ⟨e,k,m,b⟩

theorem especial
    {f : X T μ n → X T μ (j+1)} {g : X T μ (n+1) → X T μ (j+1+1)}
    (r : Ruta T μ f g) {x : Estado T μ n}
    (hx : fuerte x a) (lt : b < a) {A : Set (X T μ j)}
    (hA : A ∈ x.map (proy ∘ f)) {permitidas : Set (X T μ (j+1))}
    (hp : permitidas ∈ x.map f) :
    ∀ᶠ y in x.map f, y ∈ permitidas ∧ cuida y b A := by
  have con : (x.map f).bind media = (x.map f).map proy :=
    (torre T μ j).coherencia _ (zero_le.trans_lt lt) (r.conserva hx)
  have pasa : ∀ᶠ y in x.map f, A ∈ media y := by
    change A ∈ (x.map f).bind media
    rwa [con,Ultrafilter.map_map]
  have high := (torre T μ j).capacidad_casi_siempre _ (r.conserva hx) lt
  filter_upwards [hp,pasa,high] with y q m k
  exact ⟨q,guarda y _ k m⟩

/-- Una petición ordinaria favorable con respuestas de capacidad a permite
fijar una sola medida J. Sirve para todas las condiciones posteriores A. -/
theorem ordinaria {x : Estado T μ n} {P : Set (X T μ (n+1))}
    (h : ∀ A ∈ x, ∃ y ∈ P, (torre T μ n).fuerza y a ∧ proy y ∈ A ∧ A ∈ media y) :
    ∃ J : Estado T μ (n+1), J.map proy = x ∧ J.bind media = x ∧
      ∀ A ∈ x, ∀ᶠ y in J, y ∈ P ∧ proy y ∈ A ∧ cuida y a A := by
  let R := {y ∈ P | (torre T μ n).fuerza y a}
  have hswap : ∀ A ∈ x, ∃ y ∈ R, proy y ∈ A ∧ A ∈ media y := by
    intro A ha
    obtain ⟨y,s,k,v,m⟩ := h _ ha
    exact ⟨y,⟨s,k⟩,v,m⟩
  obtain ⟨J,hJ,p,m⟩ := (torre T μ n).ordinaria x R hswap
  let K : Estado T μ (n+1) := J
  have hK : R ∈ K := hJ
  refine ⟨K,p,m,?_⟩
  intro A hA
  have prop : ∀ᶠ y in K, proy y ∈ A := by
    change A ∈ J.map Nivel.Entrada.proj
    rwa [p]
  have pasa : ∀ᶠ y in K, A ∈ media y := by
    change A ∈ J.bind (torre T μ n).media
    rwa [m]
  filter_upwards [hK,prop,pasa] with y w z s
  exact ⟨w.1,z,guarda y _ w.2 s⟩

/-- Elección auxiliar en la rama roja. El conjunto A puede ser cualquier
intersección finita de condiciones en el estado de mayor grado. -/
theorem auxiliar {x : Estado T μ n} (hx : fuerte x a) (lt : b<a)
    {A : Set (X T μ n)} (hA : A ∈ x) :
    ∃ y : X T μ (n+1), proy y ∈ A ∧ A ∈ media y ∧ cuida y b A := by
  obtain ⟨y,p,h,m⟩ := ((torre T μ n).cap_iff x a).mp hx _ lt A hA
  exact ⟨y,p,m,guarda y _ h m⟩

theorem auxiliar_proyectada
    {f : X T μ n → X T μ i} {g : X T μ (n+1) → X T μ (i+1)}
    (r : Ruta T μ f g) {y : X T μ (n+1)} {A : Set (X T μ n)}
    (hp : proy y ∈ A) (hc : cuida y a A) (hA : A ∈ media y)
    {E : Set (X T μ i)} (le : A ⊆ f ⁻¹' E) :
    proy (g y) ∈ E ∧ E ∈ media (g y) ∧ (torre T μ i).fuerza (g y) a ∧
     ∀ᶠ v in μ, (hijo y v).map f = hijo (g y) v ∧ E ∈ hijo (g y) v ∧
        fuerte (hijo (g y) v) a := by
  have cond : ∀ᶠ v in μ, (hijo y v).map f = hijo (g y) v ∧ E ∈ hijo (g y) v ∧
        fuerte (hijo (g y) v) a := by
    filter_upwards [hc] with v hv
    have h := hv.1 _ _ _ r
    refine ⟨h,?_⟩
    rw [← h]
    exact ⟨Ultrafilter.mem_map.mpr (mem_of_superset hv.2.2.1 le),r.conserva hv.2.1⟩
  refine ⟨?_,?_,cond.mono (fun _ h => h.2.2),cond⟩
  · rw [r.anterior]
    exact le hp
  · rw [← r.promediar]
    exact Ultrafilter.mem_map.mpr (mem_of_superset hA le)

end Particion592.Proyecciones
#print axioms Particion592.Proyecciones.especial
#print axioms Particion592.Proyecciones.ordinaria
#print axioms Particion592.Proyecciones.auxiliar_proyectada
