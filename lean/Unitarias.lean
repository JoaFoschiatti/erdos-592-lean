import Restringir

/-!
# De la propagación de literales al cálculo de cláusulas

La tabla es inmutable desde el punto de vista lógico. El conjunto de
literales ya falsados usa una tabla hash, con pertenencia exacta.
-/
namespace Particion592.Verificador
open Certificados Std

instance : Hashable Literal where
  hash l := hash (2*l.id + l.signo.toNat)

abbrev Base := Array Clausula
abbrev Supuestos := HashSet Literal

def ausentes (s : Supuestos) (c : Clausula) := c.filter (fun x => !(s.contains x))

def propaga (T : Base) : List Nat → Supuestos → Bool
  | [],_ => false
  | j::p,s =>
    match T[j-1]? with
    | none => false
    | some c =>
      match ausentes s c with
      | [] => true
      | [y] => propaga T p (s.insert y.opuesto)
      | _ => false

def unitaria (T : Base) (c : Clausula) (js : List Nat) := propaga T js (HashSet.ofList c)

variable {c r : Clausula} {s : Supuestos} {x y : Literal} {p : List Nat}
    {T : Base} {v : Variables} {d : Columnas} {D : Nat} {u : Partes}

theorem sin_asignar {s : Supuestos} {x : Literal} (e : x∈r) (n : x ∉ s) :
    x ∈ ausentes s r := List.mem_filter.mpr ⟨e,by simp [n]⟩

theorem propaga_bien (u : propaga T p s) (m : ∀ x ∈ s, x∈c) :
    Conflicto T.toList c := by
  induction p generalizing s c with
  | nil => contradiction
  | cons j p ih =>
    rw [propaga] at u
    cases h : T[j-1]? with
    | none => rw [h] at u;exact (Bool.false_ne_true u).elim
    | some r =>
      have mem : r ∈ T.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)
      simp only [h] at u
      cases t : ausentes s r with
      | nil =>
        refine .todos mem ?_
        intro x hx
        apply m
        exact Classical.byContradiction fun g => by
          have e := sin_asignar hx g
          rw [t] at e
          contradiction
      | cons y q =>
        cases q with
        | nil =>
          rw [t] at u
          refine .uno y mem ?_ (ih u ?_)
          · intro x hx
            by_cases n : x ∈ s
            · exact .inr (m _ n)
            have e := sin_asignar hx n
            rw [t] at e
            exact .inl (List.mem_singleton.mp e)
          intro x hx
          exact List.mem_cons.mpr ((HashSet.mem_insert.mp hx).imp (fun t => (eq_of_beq t).symm) (m _))
        | cons => rw [t] at u; exact (Bool.false_ne_true u).elim

theorem unitaria_bien (u : unitaria T c p) : Conflicto T.toList c :=
  propaga_bien u (fun _ h => List.contains_iff_mem.mp (HashSet.mem_ofList.mp h))

inductive Origen where
  | dominio
  | perfil (sentido : Bool) (p : Receta)
  | deduccion (numeros : List Nat)

structure FilaPrueba where
  texto : Clausula
  razon : Origen

def verificarFila (D : Nat) (v : Variables) (d : Columnas) (T : Base) (x : FilaPrueba) :=
  match x.razon with
  | .dominio => probarLocal v d x.texto
  | .perfil b p => probarPerfil D v d x.texto b p
  | .deduccion p => unitaria T x.texto p

theorem fila_bien {x : FilaPrueba} (e : verificarFila D v d T x)
    (a : Admite d u) (h : ¬Cubre D (junta u)) (m : modelo (asignacion v u) T.toList) :
    satisface (asignacion v u) x.texto := by
  obtain ⟨c,s⟩ := x
  cases s with
  | dominio => exact local_bien e a
  | perfil => exact perfil_bien e a h
  | deduccion => exact (unitaria_bien e).valido m

def concluido (T : Base) := T.toList.any List.isEmpty

theorem imposible {z : Nat → Prop} (h : concluido T) (m : modelo z T.toList) : False := by
  obtain ⟨c,mem,e⟩ := List.any_eq_true.mp h
  obtain ⟨x,hx,_⟩ := m c mem
  rw [List.isEmpty_iff.mp e] at hx
  contradiction

def revisar (D : Nat) (v : Variables) (d : Columnas)
    (leer : String → FilaPrueba) : List String → Base → Bool
  | [],T => concluido T
  | t::l,T =>
    let f := leer t
    if verificarFila D v d T f then revisar D v d leer l (T.push f.texto) else false

theorem revisar_bien {f : String → FilaPrueba} {l : List String}
    (e : revisar D v d f l T) (a : Admite d u) (m : modelo (asignacion v u) T.toList) :
    Cubre D (junta u) := by
  induction l generalizing T with
  | nil => exact (imposible e m).elim
  | cons t l ih =>
    rw [revisar] at e
    split at e
    · next g =>
      apply Classical.byContradiction
      intro h
      apply h
      apply ih e
      intro c hc
      rw [Array.toList_push,List.mem_append] at hc
      rcases hc with z|z
      · exact m c z
      rw [List.mem_singleton.mp z]
      exact fila_bien g a h m
    exact (Bool.false_ne_true e).elim

end Particion592.Verificador
#print axioms Particion592.Verificador.unitaria_bien
#print axioms Particion592.Verificador.revisar_bien
