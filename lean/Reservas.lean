import Conservacion

/-!
# Peticiones en espera, con grados distintos

Cada petición es un conjunto sobre el grado exacto en que debe ser
contestada. Una familia finita queda en vigor durante una sucesión de
hijos omitidos, aun cuando el grado del estado físico disminuya.
Para la opción auxiliar se obtiene además la validez de la respuesta
proyectada en caso de que se retenga el hijo en cualquiera de las vistas.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Proyecciones
universe u v

variable {Q B : Type u} (T : Arbol Q B) (μ : Ultrafilter B)
structure Peticion where
  grado : ℕ
  acepta : Set (X T μ grado)

variable {T μ} {n m j : ℕ} {a b : O} {I : Type v} [Finite I]

def Peticion.vigente (P : Peticion T μ) (x : Estado T μ n) : Prop :=
  ∃ (f : X T μ n → X T μ P.grado) (g : X T μ (n+1) → X T μ (P.grado+1)),
    Ruta T μ f g ∧ P.acepta ∈ x.map f

def Peticion.satisfecha (P : Peticion T μ) (y : X T μ (n+1)) (a : O) : Prop :=
  ∃ (f : X T μ n → X T μ P.grado) (g : X T μ (n+1) → X T μ (P.grado+1)),
    Ruta T μ f g ∧ proy (g y) ∈ P.acepta ∧ P.acepta ∈ media (g y) ∧
       (torre T μ P.grado).fuerza (g y) a

def Bueno (y : X T μ (n+1)) (v : B) (a : O) :=
  coherente y v ∧ fuerte (hijo y v) a ∧
    (hijo y v).toFilter ≤ Filter.comap lugar (T.base (lugar y) v)

def sigue (P : I → Peticion T μ) (y : X T μ (n+1)) (a : O) :=
  ∀ᶠ v in μ, Bueno y v a ∧ ∀ i, (P i).vigente (hijo y v)

theorem Peticion.en_ruta {P : Peticion T μ} {x : Estado T μ n} (h : P.vigente x)
    {f : X T μ n → X T μ P.grado} {g : X T μ (n+1) → X T μ (P.grado+1)}
    (r : Ruta T μ f g) : P.acepta ∈ x.map f := by
  obtain ⟨_,_,e,t⟩ := h
  rw [(r.unica e).1]
  exact t

omit [Finite I] in
private theorem pasar {P : I → Peticion T μ} {A : Set (X T μ n)}
    {y : X T μ (n+1)}
    {f : (i : I) → X T μ n → X T μ (P i).grado}
    {g : (i : I) → X T μ (n+1) → X T μ ((P i).grado+1)}
    (r : ∀ i, Ruta T μ (f i) (g i)) (z : ∀ i, A ⊆ f i ⁻¹' (P i).acepta)
    (h : cuida y b A) : sigue P y b := by
  filter_upwards [h] with v hv
  refine ⟨⟨hv.1,hv.2.1,hv.2.2.2⟩,fun i => ⟨_,_,r i,?_⟩⟩
  exact Ultrafilter.mem_map.mpr (mem_of_superset hv.2.2.1 (z i))

/-- El conjunto extra R permite fijar, por ejemplo, el umbral de la etapa. -/
theorem auxiliar_simultanea {x : Estado T μ n} (hx : fuerte x a) (lt : b<a)
    (P : I → Peticion T μ) (v : ∀ i, (P i).vigente x)
    (R : Set (X T μ n)) (hR : R ∈ x) :
    ∃ y : X T μ (n+1), proy y ∈ R ∧ sigue P y b ∧ ∀ i, (P i).satisfecha y b := by
  classical
  choose f g r ok using v
  let A := R ∩ {z | ∀ i, f i z ∈ (P i).acepta}
  have u : A ∈ x := inter_mem hR (eventually_all.mpr (fun i => Ultrafilter.mem_map.mp (ok i)))
  have z : ∀ i, A ⊆ f i ⁻¹' (P i).acepta := fun _ _ h => h.2 _
  obtain ⟨y,l,m,bien⟩ := auxiliar hx lt u
  refine ⟨y,l.1,pasar r z bien,?_⟩
  intro i
  obtain ⟨e,t,j,_⟩ := auxiliar_proyectada (r i) l bien m (z i)
  exact ⟨_,_,r i,e,t,j⟩

theorem ordinaria_simultanea {x : Estado T μ n} {S : Set (X T μ (n+1))}
    (h : ∀ R ∈ x, ∃ y ∈ S, (torre T μ n).fuerza y a ∧ proy y ∈ R ∧ R ∈ media y)
    (P : I → Peticion T μ) (v : ∀ i, (P i).vigente x) :
    ∃ J : Estado T μ (n+1), J.map proy=x ∧ J.bind media=x ∧
      ∀ᶠ y in J, y ∈ S ∧ sigue P y a := by
  classical
  choose f g r ok using v
  let A := {z | ∀ i, f i z ∈ (P i).acepta}
  have u : A ∈ x := eventually_all.mpr (fun i => Ultrafilter.mem_map.mp (ok i))
  have z : ∀ i, A ⊆ f i ⁻¹' (P i).acepta := fun _ _ h => h _
  obtain ⟨J,t,b,k⟩ := ordinaria h
  refine ⟨J,t,b,?_⟩
  filter_upwards [k A u] with y hy
  exact ⟨hy.1,pasar r z hy.2.2⟩

theorem especial_simultanea {x : Estado T μ n} (hx : fuerte x a) (lt : b<a)
    {f : X T μ n → X T μ (j+1)} {g : X T μ (n+1) → X T μ (j+1+1)}
    (r : Ruta T μ f g)
    (P : I → Peticion T μ) (v : ∀ i, (P i).vigente x) (menor : ∀ i, (P i).grado ≤ j)
    {S : Set (X T μ (j+1))} (hS : S ∈ x.map f) :
    ∀ᶠ y in x.map f, y ∈ S ∧ sigue P y b := by
  classical
  choose p q t using fun i => Ruta.hay T μ (menor i)
  let A := {z | ∀ i, p i z ∈ (P i).acepta}
  have u : A ∈ x.map (proy ∘ f) := by
    refine eventually_all.mpr ?_
    intro i
    exact Peticion.en_ruta (v i) ((Ruta.paso (t i)).despues r)
  have z : ∀ i, A ⊆ p i ⁻¹' (P i).acepta := fun _ _ h => h _
  filter_upwards [especial r hx lt u hS] with y hy
  exact ⟨hy.1,pasar t z hy.2⟩

end Particion592.Proyecciones
#print axioms Particion592.Proyecciones.auxiliar_simultanea
#print axioms Particion592.Proyecciones.ordinaria_simultanea
#print axioms Particion592.Proyecciones.especial_simultanea
