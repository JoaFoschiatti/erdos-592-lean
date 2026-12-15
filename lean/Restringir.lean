import Restar
import Clausulas

/-!
# Interpretar los literales como predicados de tramos

Al suponer falsa una cláusula, solo se restringe la columna de cada
literal. Si se vacía una columna, la cláusula es válida. Si las tres
lecturas aceptan el producto restante, cualquier excepción da un perfil.
-/
namespace Particion592.Verificador
open Certificados

structure Condicion where
  col : Nat
  predicado : AF
  deriving Inhabited

abbrev Variables := Array Condicion

def buscar (v : Variables) (id : Nat) := v[id-1]?.getD ⟨0,#[]⟩

def observa (p : Condicion) (z : Partes) :=
  acepta p.predicado (z[p.col]?.getD [])

def asignacion (v : Variables) (z : Partes) (id : Nat) := observa (buscar v id) z=true

def limita (p : AF) (pos : Bool) : Nat → Columnas → Option Columnas
  | _,[] => none
  | 0,a::l => (producto a p (fun x y => x && (y != pos))).map (fun d => d::l)
  | j+1,a::l => (limita p pos j l).map (List.cons a)

def supone (v : Variables) : Clausula → Columnas → Option Columnas
  | [],d => some d
  | x::c,d =>
    let p := buscar v x.id
    (limita p.predicado x.signo p.col d).bind (supone v c)

variable {d e : Columnas} {u : Partes} {v : Variables} {c : Clausula}
  {p : AF} {pos : Bool} {j D : Nat}

theorem limita_bien (h : limita p pos j d=some e) (a : Admite d u)
    (ne : acepta p (u[j]?.getD []) ≠ pos) : Admite e u := by
  induction j generalizing d e u with
  | zero =>
    cases d with
    | nil => cases h
    | cons b d =>
      cases u with
      | nil => exact False.elim a
      | cons w u =>
        rw [limita] at h
        obtain ⟨t,g,rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨a.1,?_,a.2.2⟩
        have n : acepta p w≠pos := ne
        rw [producto_bien g a.1]
        simp [n,a.2.1]
  | succ j ih =>
    cases d with
    | nil => cases h
    | cons b d =>
      cases u with
      | nil => exact False.elim a
      | cons w u =>
        rw [limita] at h
        obtain ⟨t,g,rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨a.1,a.2.1,ih g a.2.2 ne⟩

theorem falsa {x : Literal} (h : ¬cierto (asignacion v u) x) :
    observa (buscar v x.id) u≠x.signo := by
  intro eq
  apply h
  unfold cierto asignacion
  rw [eq]
  cases x.signo <;> simp

theorem supone_bien (h : supone v c d=some e) (a : Admite d u)
    (no : ¬satisface (asignacion v u) c) : Admite e u := by
  induction c generalizing d with
  | nil => cases h;exact a
  | cons x c ih =>
    rw [supone] at h
    obtain ⟨_,k,t⟩ := Option.bind_eq_some_iff.mp h
    exact ih t (limita_bien k a (falsa (x:=x) (v:=v) (u:=u)
      (fun r => no ⟨x,List.mem_cons_self,r⟩))) fun ⟨y,u,e⟩ => no ⟨y,List.mem_cons_of_mem _ u,e⟩

def ninguna (d : Columnas) := d.any vacio

theorem alguna (h : Admite d u) : ¬ninguna d := by
  intro f
  obtain ⟨a,e,t⟩ := List.any_eq_true.mp f
  clear f
  induction d generalizing u with
  | nil => contradiction
  | cons b d ih =>
    cases u with
    | nil => contradiction
    | cons w u =>
      rcases List.mem_cons.mp e with rfl|q
      · exact Bool.false_ne_true ((vacio_no t w).symm.trans h.2.1)
      exact ih h.2.2 q

def probarLocal (v : Variables) (d : Columnas) (c : Clausula) :=
  ((supone v c d).map ninguna).getD false

theorem local_bien (h : probarLocal v d c) (g : Admite d u) :
    satisface (asignacion v u) c := by
  unfold probarLocal at h
  cases e : supone v c d with
  | none => rw [e] at h;exact (Bool.false_ne_true h).elim
  | some t =>
    rw [e] at h
    exact Classical.byContradiction (fun no => alguna (supone_bien e g no) h)

def conSentido (b : Bool) (d : Columnas) := if b then invertir d else some d

def probarPerfil (D : Nat) (v : Variables) (d : Columnas) (c : Clausula) (b : Bool) (P : Receta) :=
  P.perfil.numero ≤ D+3 &&
    match (supone v c d).bind (conSentido b), tresMaquinas P with
    | some t,some r => r.prueba t
    | _,_ => false

theorem perfil_bien {b : Bool} {P : Receta} (h : probarPerfil D v d c b P)
    (g : Admite d u) (z : ¬Cubre D (junta u)) : satisface (asignacion v u) c := by
  apply Classical.byContradiction
  intro no
  apply z
  obtain ⟨le,f⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨P.perfil,P.correcta,of_decide_eq_true le,?_⟩
  cases y : (supone v c d).bind (conSentido b) with
  | none => rw [y] at f; exact (Bool.false_ne_true f).elim
  | some t =>
    rw [y] at f
    cases x : tresMaquinas P with
    | none => rw [x] at f;exact (Bool.false_ne_true f).elim
    | some r =>
      rw [x] at f
      obtain ⟨s,hs,ht⟩ := Option.bind_eq_some_iff.mp y
      have a := supone_bien hs g no
      cases b
      · change some s=some t at ht
        cases ht
        exact .inl (prueba_bien x f a)
      right
      rw [← junta_gira]
      exact prueba_bien x f (invertir_bien ht a)

end Particion592.Verificador
#print axioms Particion592.Verificador.perfil_bien
#print axioms Particion592.Verificador.local_bien
