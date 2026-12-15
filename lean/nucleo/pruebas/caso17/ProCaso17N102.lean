import LocCaso17
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso17
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg102extra : Nat := tomaNumero% "datos/P17-102.extra"
noncomputable def pg102M : Mundo := presenta baseL 102 pg102extra

private noncomputable def pg102G : Grupo := tomaGrupo% "datos/P17-102.serie"
private theorem pg102Gf0 : pg102G.t.bien pg102M.n pg102M.w := by decide +kernel
private theorem pg102Gf1 : buscar pg102M pg102G.b pg102G.mascara pg102G.t.a pg102G.d.a pg102G.a := by decide +kernel
private theorem pg102Gf2 : buscar pg102M pg102G.b pg102G.mascara pg102G.t.b pg102G.d.b pg102G.l := by decide +kernel
private theorem pg102Gf3 : buscar pg102M pg102G.b pg102G.mascara pg102G.t.c pg102G.d.c pg102G.c := by decide +kernel
private theorem pg102Gf4 : enlaza pg102M pg102G.t pg102G.d 1 pg102G.u := by decide +kernel
private theorem pg102Gf5 : enlaza pg102M pg102G.t pg102G.d 2 pg102G.v := by decide +kernel
private theorem pg102Gf6 : enlaza pg102M pg102G.t pg102G.d 3 pg102G.w := by decide +kernel
private theorem reglaspg102G : Reglas pg102M pg102G :=
  ⟨pg102Gf0,pg102Gf1,pg102Gf2,pg102Gf3,pg102Gf4,pg102Gf5,pg102Gf6⟩

private noncomputable def pg102F : Placa := tomaPlaca% "datos/P17-102.placa"
private theorem pg102Ff0 : pg102F.normal := by decide +kernel
private theorem pg102Ff1 : sinLetras pg102F.n pg102F.nodos := by decide +kernel
private theorem pg102Ff2 : pg102F.giros := by decide +kernel
private theorem pg102Ff3 : seguidas pg102F.m pg102F.nodos pg102F.cola pg102F.reforzar := by decide +kernel
private theorem pg102Ff4 : presenteEn pg102F.n pg102F.nodos pg102F.pago pg102F.acierto := by decide +kernel
private theorem pg102Ff5 : presenteEn pg102F.n pg102F.nodos pg102F.falta pg102F.fallo := by decide +kernel
private theorem pg102Ff6 : buscar pg102M pg102G.b pg102G.mascara pg102F.idiomas pg102F.destinos pg102F.busqueda := by decide +kernel
private theorem pg102Ff7 : saltos pg102M pg102F.n pg102F.nodos pg102F.falta pg102F.idiomas pg102F.destinos := by decide +kernel
private theorem pg102Ff8 : bordes pg102M.n pg102F.n pg102G.t pg102F.nodos pg102F.pago pg102F.cola := by decide +kernel
private theorem pg102Ff9 : pg102F.publica := by decide +kernel
private theorem listapg102F : Lista pg102M pg102G pg102F :=
  ⟨pg102Ff0,pg102Ff1,pg102Ff2,pg102Ff3,pg102Ff4,pg102Ff5,pg102Ff6,pg102Ff7,pg102Ff8,pg102Ff9⟩

private noncomputable def pg102T : TablaProducto := tomaProducto% "datos/P17-102.prod"
private theorem pg102Tf0 : pg102M.w=28 := by decide +kernel
private theorem pg102Tf1 : acaba pg102M.n pg102T.t := by decide +kernel
private theorem pg102Tf2 : registro pg102M.m pg102T.inicio.cant pg102T.t pg102T.inicio.datos := by decide +kernel
private theorem pg102Tf3 : indica pg102M.m pg102T.lista pg102T.inicio.control := by decide +kernel
private theorem pg102Tf4 : carga pg102M.m pg102T.lista pg102T.t pg102T.v pg102T.completar := by decide +kernel
private theorem pg102Tf5 : buscar pg102M pg102T.b pg102T.mascara pg102T.t.a pg102T.d.x pg102T.da := by decide +kernel
private theorem pg102Tf6 : buscar pg102M pg102T.b pg102T.mascara pg102T.t.b pg102T.d.y pg102T.db := by decide +kernel
private theorem pg102Tf7 : enLetra pg102M pg102T.t pg102T.d 1 pg102T.uno := by decide +kernel
private theorem pg102Tf8 : enLetra pg102M pg102T.t pg102T.d 2 pg102T.dos := by decide +kernel
private theorem pg102Tf9 : enLetra pg102M pg102T.t pg102T.d 3 pg102T.tres := by decide +kernel
private theorem pg102Tf10 : porTres pg102M pg102T.t pg102T.v pg102T.d pg102T.separador := by decide +kernel
private theorem prodpg102T : Probada pg102M pg102T :=
  ⟨pg102Tf0,pg102Tf1,pg102Tf2,pg102Tf3,pg102Tf4,pg102Tf5,pg102Tf6,pg102Tf7,pg102Tf8,pg102Tf9,pg102Tf10⟩

private noncomputable def pg102Y0 : Coleccion Testigo := tomaTestigos% "datos/P17-102-0.ped"
private theorem okpg102Y0 : pg102Y0.todas
    (Testigo.ver columnas pg102F.carta pg102T.inicio sinGiros) := by decide +kernel

private noncomputable def pg102Y1 : Coleccion Testigo := tomaTestigos% "datos/P17-102-1.ped"
private theorem okpg102Y1 : pg102Y1.todas
    (Testigo.ver columnas pg102F.carta pg102T.inicio sinGiros) := by decide +kernel

private noncomputable def pg102Y2 : Coleccion Testigo := tomaTestigos% "datos/P17-102-2.ped"
private theorem okpg102Y2 : pg102Y2.todas
    (Testigo.ver columnas pg102F.carta pg102T.inicio sinGiros) := by decide +kernel

private noncomputable def pg102Y3 : Coleccion Testigo := tomaTestigos% "datos/P17-102-3.ped"
private theorem okpg102Y3 : pg102Y3.todas
    (Testigo.ver columnas pg102F.carta pg102T.inicio sinGiros) := by decide +kernel

noncomputable def pg102Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg102Y0) (bancoP pg102Y1)) (Coleccion.rama (bancoP pg102Y2) (bancoP pg102Y3)))

theorem pg102Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg102M A 102) :
    Acredita (Excepcion A columnas) pg102Banco := by
  have a := listapg102F.menu reglaspg102G (M:=A) h
  have u := prodpg102T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg102Y0) (aceptaP z a u (no_gira _) okpg102Y1)) (acreditar (aceptaP z a u (no_gira _) okpg102Y2) (aceptaP z a u (no_gira _) okpg102Y3)))

#print axioms pg102Verificado

end Particion592.Nucleo.Caso17
