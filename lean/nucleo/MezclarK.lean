import ContratoK

/-!
# Consultar bancos contiguos

Para las restas de lenguajes de mayor tamaño, una misma tabla de ternas
puede usar el final de un banco y el principio del siguiente. Se elige
uno de los dos directorios por fila. Los dos tienen la misma parte base.
-/
namespace Particion592.Nucleo

structure Sector where
  grupo : Grupo
  otro : Nat
  elige : Nat

variable {A : Mundo} {S : Sector} {i x y : Nat} {r : Red}

def Sector.doble (s : Sector) (A : Mundo) :=
  opcion (repetir A.n s.elige 7)
    (A.directorio s.grupo.b s.grupo.mascara) (A.directorio s.otro s.grupo.mascara)

def Sector.bien (s : Sector) (A : Mundo) :=
  4*A.w≤128 && s.grupo.b<tam A.w && s.otro<tam A.w &&
  let d := A.directorio s.grupo.b s.grupo.mascara
  let e := A.directorio s.otro s.grupo.mascara
  corte A.n (4*A.w) d==d && corte A.n (4*A.w) e==e &&
    corte A.n (4*A.w) (s.doble A)==s.doble A

def Sector.busca (s : Sector) (A : Mundo) (q d : Nat) (r : Red) :=
  contiene A.n (4*A.w) (s.doble A) (empaquetar A.n (3*A.w) d (bajar A.n 1 q)) r

theorem Sector.consulta (p : S.bien A) (hi : i<A.n) :
    let z := fila A.n i (S.doble A)
    A.bruto (z >>> (3*A.w))=z%2^(3*A.w) := by
  simp only [bien,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,tam_eq] at p
  obtain ⟨⟨⟨w,l⟩,u⟩,⟨⟨h1,h2⟩,v⟩⟩ := p
  have q : 3*A.w≤128 := by omega
  have g := congrArg (fila A.n i) v
  have wh : 4*A.w≤2^7 := w
  unfold doble at g
  rw [elegir_tramo hi wh,Nat.mod_eq_of_lt (ancho_columna hi h1),
    Nat.mod_eq_of_lt (ancho_columna hi h2)] at g
  dsimp only
  unfold doble
  rw [← g]
  split
  · exact direccion_directorio q l hi
  exact direccion_directorio q u hi

theorem Sector.asociado (p : S.bien A) (g : S.busca A x y r) : Asociado A x y := by
  intro i hi
  obtain ⟨j,hj,e⟩ := contiene_bien g i hi
  have a := Sector.consulta p hj
  dsimp only at a
  rw [← e,leer_empaque hi,arriba,abajo,leer_bajar hi] at a
  exact a

structure Completa (A : Mundo) (S : Sector) : Prop where
  datos : S.bien A
  ok : S.grupo.t.bien A.n A.w
  a : S.busca A S.grupo.t.a S.grupo.d.a S.grupo.a
  b : S.busca A S.grupo.t.b S.grupo.d.b S.grupo.l
  c : S.busca A S.grupo.t.c S.grupo.d.c S.grupo.c
  u : enlaza A S.grupo.t S.grupo.d 1 S.grupo.u
  v : enlaza A S.grupo.t S.grupo.d 2 S.grupo.v
  w : enlaza A S.grupo.t S.grupo.d 3 S.grupo.w
  ex : exporta A S.grupo.k S.grupo.t S.grupo.p

theorem Completa.serie (p : Completa A S) : Serie A S.grupo.k S.grupo.p := by
  have f (x : Nat) (r : Red) (e : enlaza A S.grupo.t S.grupo.d x r) :
      Continua A S.grupo.t x :=
    sucesores p.ok (Sector.asociado p.datos p.a) (Sector.asociado p.datos p.b)
      (Sector.asociado p.datos p.c) (contiene_bien e)
  exact exportado (validar p.ok (f _ _ p.u) (f _ _ p.v) (f _ _ p.w)) p.ex

end Particion592.Nucleo
#print axioms Particion592.Nucleo.Completa.serie
