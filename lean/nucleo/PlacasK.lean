import BordesK

/-!
# Prueba agrupada de los programas

El primer control verifica las dos ternas por sufijo y su clausura.
El segundo reúne las consultas a la tabla de nodos y las transiciones
de los demás símbolos.
-/
namespace Particion592.Nucleo
variable {A M : Mundo} {G : Grupo} 

def inerte (A : Mundo) := franja A.n 1 0 (3*A.w) (A.banco 0)==0

theorem muerto (p : inerte A) : Muerto A := by
  have hi : 0+0<A.n := tam_pos _
  have k := lee_franja (x:=A.banco 0) (w:=3*A.w) (by decide : 0<1) hi
  rw [eq_of_beq (show franja A.n 1 0 (3*A.w) (A.banco 0)==0 from p),
    leer_cero (by decide : 0<1),Nat.zero_add] at k
  have e (x : Nat) : A.salto 0 x=0 := by
    simp [Mundo.salto,Mundo.bruto,← k,zona]
  intro w ok
  clear ok
  induction w with
  | nil => rfl
  | cons x w ih => simpa [Mundo.acepta,e] using ih

structure Reglas (A : Mundo) (G : Grupo) : Prop where
  ok : G.t.bien A.n A.w
  a : buscar A G.b G.mascara G.t.a G.d.a G.a
  b : buscar A G.b G.mascara G.t.b G.d.b G.l
  c : buscar A G.b G.mascara G.t.c G.d.c G.c
  u : enlaza A G.t G.d 1 G.u
  v : enlaza A G.t G.d 2 G.v
  w : enlaza A G.t G.d 3 G.w

theorem Reglas.bien (p : Reglas A G) (h : Coinciden A M G.b) : Correctas M G.t := by
  have y : G.t.bien M.n M.w := by rw [h.tam,h.ancho];exact p.ok
  have k (x : Nat) (r : Red) (e : enlaza A G.t G.d x r) : Continua M G.t x :=
    sucesores y (buscado (h.busca p.a)) (buscado (h.busca p.b)) (buscado (h.busca p.c))
      (contiene_bien (h.une e))
  exact validar y (k 1 _ p.u) (k 2 _ p.v) (k 3 _ p.w)

structure Placa where
  m : Nat
  nodos : Nodo
  cola : Nodo
  pago : Nodo
  falta : Nodo
  reforzar : Red
  acierto : Red
  fallo : Red
  idiomas : Nat
  destinos : Nat
  busqueda : Red
  carta : Menu

def Placa.n (p : Placa) := tam p.m

def Placa.normal (p : Placa) :=
  p.nodos.normal p.n && p.cola.normal p.n && p.pago.normal p.n && p.falta.normal p.n

def Placa.giros (p : Placa) :=
  validaRotacion p.n p.nodos p.pago 0 &&
  validaRotacion p.n p.nodos p.falta (dig p.n 10 p.nodos.codigo)

def Placa.publica (p : Placa) :=
  ordenado p.m 5 && p.n==p.carta.n &&
  corte 1 (32*p.n) (volcar p.m 5 p.nodos.codigo) == p.carta.claves &&
  corte 1 (32*p.n) (volcar p.m 5 p.nodos.dos) == p.carta.idiomas

structure Lista (A : Mundo) (G : Grupo) (p : Placa) : Prop where
  normales : p.normal
  fin : sinLetras p.n p.nodos
  roto : p.giros
  cola : seguidas p.m p.nodos p.cola p.reforzar
  pasa : presenteEn p.n p.nodos p.pago p.acierto
  queda : presenteEn p.n p.nodos p.falta p.fallo
  entrada : buscar A G.b G.mascara p.idiomas p.destinos p.busqueda
  interna : saltos A p.n p.nodos p.falta p.idiomas p.destinos
  borde : bordes A.n p.n G.t p.nodos p.pago p.cola
  carta : p.publica

variable {p : Placa}

theorem Lista.fiel (v : Lista A G p) (u : Reglas A G) (h : Coinciden A M G.b) :
    Fiel M (Asociacion p.n (p.nodos.filaDe p.n)) := by
  have g := v.normales
  simp only [Placa.normal,Bool.and_eq_true] at g
  obtain ⟨⟨⟨g1,g2⟩,g3⟩,g4⟩ := g
  obtain ⟨r1,r2⟩ := Bool.and_eq_true_iff.mp v.roto
  have s : saltos M p.n p.nodos p.falta p.idiomas p.destinos := by
    simpa only [saltos,alojado,saltaBien,saltar,destino,h.tam,h.ancho] using v.interna
  have b : bordes M.n p.n G.t p.nodos p.pago p.cola := by rw [h.tam];exact v.borde
  apply anota
  intro i hi
  have pub {h : Nat} := interiores (h:=h) s (buscado (Coinciden.busca ‹Coinciden A M G.b› v.entrada)) g1 g4 hi
  obtain ⟨f0,f1⟩ := oferta_extremos hi (u.bien h) b g3 g2
  have y : p.nodos.filaDe p.n (p.nodos.filaDe p.n i).cola = p.cola.filaDe p.n i :=
    seguida g1 g2 hi v.cola
  constructor
  · exact vacio_bien hi g1 v.fin
  · intro k
    rw [y]
    exact ⟨f0 k,fun h l r => (pub l r).1 k⟩
  intro k
  rw [y]
  have a := existe_rotado g1 g3 hi v.pasa r1 k
  have c := existe_rotado g1 g4 hi v.queda r2 k
  rw [Nat.zero_testBit] at a
  rw [lee_dig hi] at c
  exact ⟨_,_,a,c,f1 k,fun h l r => (pub l r).2 k⟩

theorem Lista.menu (v : Lista A G p) (u : Reglas A G) (h : Coinciden A M G.b) :
    p.carta.bien M := by
  have g := v.carta
  simp only [Placa.publica,Bool.and_eq_true,beq_iff_eq] at g
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := g
  have n := v.normales
  simp only [Placa.normal,Bool.and_eq_true] at n
  refine ⟨p.nodos.filaDe p.n,by rw [← b];exact v.fiel u h,?_⟩
  intro i hi
  rw [← b] at hi
  have r := cabe_nodo n.1.1.1 hi
  have campo28 (x y : Nat) (t : fila p.n i x<2^28)
      (e : corte 1 (32*p.n) (volcar p.m 5 x)=y) : campo y i = fila p.n i x := by
    have l : p.n≤tam p.m := Nat.le_refl _
    exact (del_prefijo (x:=x) a l hi e).trans (Nat.mod_eq_of_lt
      (Nat.lt_trans t (by decide : 2^28<2^32)))
  exact ⟨campo28 _ _ r.codigo c,campo28 _ _ r.dos d⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.Lista.menu
