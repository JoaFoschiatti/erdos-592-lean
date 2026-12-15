import PeticionesK

/-!
# Verificación final de las cláusulas de perfil
-/
namespace Particion592.Nucleo
open Verificador (Partes junta Cubre junta_gira)

structure Testigo where
  opt : List Nat
  giros : List Nat
  arranque : Inicio
  lugar : Nat

def Testigo.chequear (t : Testigo) (d : Menu) (o : Origenes) (l : List Nat) :=
  consulta o t.lugar (campo d.idiomas t.arranque.ab) l &&
  consulta o (t.lugar+1) (campo d.idiomas t.arranque.ac) l &&
  consulta o (t.lugar+2) (campo d.idiomas t.arranque.bc) l

def Testigo.ver (R : Cabecera) (d : Menu) (o : Origenes) (E : Espejos) (t : Testigo) :=
  t.opt.length==R.cantidad && propios R 0 t.opt && t.arranque.casa d &&
  let l := pide R 0 t.opt
  if t.giros.isEmpty then t.chequear d o l
  else verificaGiro E l t.giros && t.chequear d o (reflejadas E t.giros)

variable {R : Cabecera} {d : Menu} {o : Origenes} {E : Espejos} {t : Testigo}
    {A : Mundo} {l : List Nat} {s : Partes}

theorem Testigo.resuelve (z : Muerto A) (u : d.bien A) (v : Sirven A o)
    (g : t.arranque.casa d) (b : t.chequear d o l) (e : Autorizadas A l s) :
    Cubre 15 (junta s) := by
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨a,f⟩ := Bool.and_eq_true_iff.mp a
  exact (Inicio.correcto z u g).cubre e.bien (consultar v a _ e) (consultar v f _ e)
    (consultar v c _ e)

theorem Testigo.bien (z : Muerto A) (u : d.bien A) (v : Sirven A o) (f : E.fiel A)
    (e : Testigo.ver R d o E t) :
    Deducible (Excepcion A R) (mascara (declaraciones t.opt)) := by
  rintro _ ⟨U,a,contra,rfl⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨g,k⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨l,q⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨len,p⟩ := Bool.and_eq_true_iff.mp l
  have n := eq_of_beq len
  have b := elecciones a (by omega) (show propios R 0 t.opt from p) (fun i hi =>
    (Bool.not_eq_true _).mp (fun h => no ⟨i,en_mascara hi,h⟩))
  rw [n,← List.range_eq_range'] at b
  apply contra
  dsimp only at k
  split at k
  · exact Testigo.resuelve z u v q k b
  obtain ⟨r,h⟩ := Bool.and_eq_true_iff.mp k
  have x := Testigo.resuelve z u v q h (Autorizadas.giro f r b)
  rw [junta_gira] at x
  exact x.girar

def bancoP (s : Coleccion Testigo) := s.map fun t => mascara (declaraciones t.opt)

theorem aceptaP {s : Coleccion Testigo}
    (z : Muerto A) (u : d.bien A) (v : Sirven A o) (f : E.fiel A)
    (e : s.todas (Testigo.ver R d o E)) :
    Acredita (Excepcion A R) (bancoP s) := by
  intro i
  rw [bancoP,Coleccion.en_map]
  exact Testigo.bien z u v f (Coleccion.de_todas e i)

def sinGiros : Espejos := ⟨0,0,0⟩

theorem no_gira (A : Mundo) : sinGiros.fiel A := fun i h => (Nat.not_lt_zero i h).elim

end Particion592.Nucleo
#print axioms Particion592.Nucleo.aceptaP
