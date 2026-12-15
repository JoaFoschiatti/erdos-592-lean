import Silencio
import Mathlib.Data.Fintype.Sigma

/-!
# Un lenguaje de descripciones para los hijos de un nodo

Hay una casilla por grado disponible. Una casilla vacía se salta. Una
casilla compartida aporta exactamente un hijo en cada vista y una privada
aporta uno o más hijos a la suya. La lista concreta de hijos no forma
parte del conjunto finito de descripciones.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso

abbrev Casilla (G : Type) := Option (Bool × G)
abbrev Pauta (G : Type) (n : ℕ) := {l : List (Casilla G) // l.length=n}

theorem pocas_listas (G : Type) [Finite G] (n : ℕ) : Finite {l : List G // l.length=n} := by
  let _ : Finite (Corta G n) := finita_corta n
  let f := fun l : {l : List G // l.length=n} => (⟨l.val,l.property.le⟩ : Corta G n)
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun x => x.val) e))

instance {G : Type} [Finite G] {n : ℕ} : Finite (Pauta G n) :=
  pocas_listas _ _

variable {G M : Type} {g : G} {s : List M} {t : List G} {l : List (Casilla G)}
  {D : G → Adorno M} {z : Lista} {Z : G → Banda}

def sola (g : G) : Casilla G := some (false,g)
def varias (g : G) : Casilla G := some (true,g)

def permite : List (Casilla G) → Set (List G)
  | [] => {[]}
  | none::l => permite l
  | some (false,g)::l => {t | ∃ u ∈ permite l, t=g::u}
  | some (true,g)::l => {t | ∃ u ∈ permite l, ∃ n, t=List.replicate (n+1) g ++ u}

def region (Z : G → Banda) : List (Casilla G) → Banda
  | [] => ∅
  | none::l => region Z l
  | some (_,g)::l => Z g ∪ region Z l

def lee (D : G → Adorno M) (l : List (Casilla G)) :=
  lenguaje D (permite l)

def lee_grupo (D : G → Adorno M) {n : ℕ} (u : Pauta G n) : Adorno (Grupo M) :=
  fun s => lee D u.val s.val

theorem base_lee (D : G → Adorno M) : lee D [] = Fijo [] := by
  funext s l
  simp only [lee,lenguaje,permite,mem_singleton_iff,exists_eq_left,decora,Fijo]

theorem lee_sola (D : G → Adorno M) (l : List (Casilla G)) (g : G) :
    lee D (sola g::l) = Agrega (D g) (lee D l) := by
  funext s z
  apply propext
  constructor
  · rintro ⟨t,⟨u,h,rfl⟩,d⟩
    cases s with
    | nil => contradiction
    | cons m s =>
      obtain ⟨r,a,w,b,c⟩ := d
      exact ⟨r,a,w,⟨u,h,b⟩,c⟩
  intro d
  cases s with
  | nil => contradiction
  | cons m s =>
    obtain ⟨r,a,w,⟨u,h,b⟩,c⟩ := d
    exact ⟨g::u,⟨u,h,rfl⟩,r,a,w,b,c⟩

theorem lee_repite (D : G → Adorno M) (l : List (Casilla G)) (g : G) :
    (∃ t ∈ permite l, ∃ n, decora D (List.replicate n g ++ t) s z) ↔
    Repite (D g) (lee D l) s z := by
  constructor
  · rintro ⟨t,ht,n,u⟩
    induction n generalizing s z with
    | zero => exact .fin ⟨t,ht,u⟩
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append] at u
      cases s with
      | nil => contradiction
      | cons m s =>
        obtain ⟨r,a,w,b,rfl⟩ := u
        exact .paso a (ih b)
  intro h
  induction h with
  | fin e =>
    obtain ⟨t,a,d⟩ := e
    exact ⟨t,a,0,d⟩
  | @paso m u s v a _ ih =>
    obtain ⟨t,b,n,d⟩ := ih
    refine ⟨t,b,n+1,?_⟩
    rw [List.replicate_succ,List.cons_append]
    exact ⟨u,a,v,d,rfl⟩

theorem lee_varias (D : G → Adorno M) (l : List (Casilla G)) (g : G) :
    lee D (varias g::l) = Agrega (D g) (Repite (D g) (lee D l)) := by
  funext s z
  apply propext
  constructor
  · rintro ⟨t,⟨u,h,n,rfl⟩,d⟩
    rw [List.replicate_succ,List.cons_append] at d
    cases s with
    | nil => contradiction
    | cons m s =>
      obtain ⟨r,a,w,b,c⟩ := d
      exact ⟨r,a,w,(lee_repite D l g).mp ⟨u,h,n,b⟩,c⟩
  intro d
  cases s with
  | nil => contradiction
  | cons m s =>
    obtain ⟨r,a,w,b,c⟩ := d
    obtain ⟨u,h,n,e⟩ := (lee_repite D l g).mpr b
    refine ⟨_,⟨u,h,n,rfl⟩,?_⟩
    rw [List.replicate_succ,List.cons_append]
    exact ⟨r,a,w,e,c⟩

theorem pocas_decoraciones (d : ∀ g, Pocos (D g)) (t : List G) : Pocos (decora D t) := by
  intro s
  induction t generalizing s with
  | nil =>
    exact Finite.of_injective (fun _ => ()) (fun x y _ => Subtype.ext
      (x.property.2.trans y.property.2.symm))
  | cons g t ih =>
    cases s with
    | nil => exact Finite.of_injective (fun _ => ()) (by intro x;exact False.elim x.property)
    | cons m s =>
      let _ := d g m
      let _ := ih s
      let W := {r // D g m r} × {w // decora D t s w}
      have h (x : {l // decora D (g::t) (m::s) l}) :
          ∃ u : W, x.val=u.1.val++u.2.val := by
        obtain ⟨r,a,w,b,e⟩ := x.property
        exact ⟨(⟨r,a⟩,⟨w,b⟩),e⟩
      apply Finite.of_injective (fun x => (h x).choose)
      intro x y e
      apply Subtype.ext
      dsimp only at e
      rw [(h x).choose_spec,(h y).choose_spec,e]

theorem pocas_lecturas [Finite G] (d : ∀ g, Pocos (D g)) (l : List (Casilla G)) :
    Pocos (lee D l) := by
  intro s
  let I := {t : List G // t.length=s.length}
  let _ : Finite I := pocas_listas _ _
  let _ (t : I) := pocas_decoraciones d t.val s
  classical
  let _ := Fintype.ofFinite I
  let _ (t : I) := Fintype.ofFinite {w // decora D t.val s w}
  let U := Σ t : I, {w // decora D t.val s w}
  have h (x : {w // lee D l s w}) : ∃ u : U, x.val=u.2.val := by
    obtain ⟨t,_,a⟩ := x.property
    exact ⟨⟨⟨t,largo_decora a⟩,⟨x.val,a⟩⟩,rfl⟩
  apply Finite.of_injective (fun x => (h x).choose)
  intro x y e
  apply Subtype.ext
  dsimp only at e
  rw [(h x).choose_spec,(h y).choose_spec,e]

theorem en_grupo {n : ℕ} {p : Pauta G n} {s : Option (Grupo M)}
    (h : Presente (lee_grupo D p) s z) : Paquete (lee D p.val) s z := by
  obtain ⟨m,rfl,e⟩ := h
  exact e

end Particion592.Interaccion
#print axioms Particion592.Interaccion.lee_varias
#print axioms Particion592.Interaccion.pocas_lecturas
