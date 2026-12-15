import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg42extra : Nat := tomaNumero% "datos/P5-42.extra"
noncomputable def pg42M : Mundo := presenta baseL 42 pg42extra

private noncomputable def pg42G : Grupo := tomaGrupo% "datos/P5-42.serie"
private theorem pg42Gf0 : pg42G.t.bien pg42M.n pg42M.w := by decide +kernel
private theorem pg42Gf1 : buscar pg42M pg42G.b pg42G.mascara pg42G.t.a pg42G.d.a pg42G.a := by decide +kernel
private theorem pg42Gf2 : buscar pg42M pg42G.b pg42G.mascara pg42G.t.b pg42G.d.b pg42G.l := by decide +kernel
private theorem pg42Gf3 : buscar pg42M pg42G.b pg42G.mascara pg42G.t.c pg42G.d.c pg42G.c := by decide +kernel
private theorem pg42Gf4 : enlaza pg42M pg42G.t pg42G.d 1 pg42G.u := by decide +kernel
private theorem pg42Gf5 : enlaza pg42M pg42G.t pg42G.d 2 pg42G.v := by decide +kernel
private theorem pg42Gf6 : enlaza pg42M pg42G.t pg42G.d 3 pg42G.w := by decide +kernel
private theorem reglaspg42G : Reglas pg42M pg42G :=
  ⟨pg42Gf0,pg42Gf1,pg42Gf2,pg42Gf3,pg42Gf4,pg42Gf5,pg42Gf6⟩

private noncomputable def pg42F : Placa := tomaPlaca% "datos/P5-42.placa"
private theorem pg42Ff0 : pg42F.normal := by decide +kernel
private theorem pg42Ff1 : sinLetras pg42F.n pg42F.nodos := by decide +kernel
private theorem pg42Ff2 : pg42F.giros := by decide +kernel
private theorem pg42Ff3 : seguidas pg42F.m pg42F.nodos pg42F.cola pg42F.reforzar := by decide +kernel
private theorem pg42Ff4 : presenteEn pg42F.n pg42F.nodos pg42F.pago pg42F.acierto := by decide +kernel
private theorem pg42Ff5 : presenteEn pg42F.n pg42F.nodos pg42F.falta pg42F.fallo := by decide +kernel
private theorem pg42Ff6 : buscar pg42M pg42G.b pg42G.mascara pg42F.idiomas pg42F.destinos pg42F.busqueda := by decide +kernel
private theorem pg42Ff7 : saltos pg42M pg42F.n pg42F.nodos pg42F.falta pg42F.idiomas pg42F.destinos := by decide +kernel
private theorem pg42Ff8 : bordes pg42M.n pg42F.n pg42G.t pg42F.nodos pg42F.pago pg42F.cola := by decide +kernel
private theorem pg42Ff9 : pg42F.publica := by decide +kernel
private theorem listapg42F : Lista pg42M pg42G pg42F :=
  ⟨pg42Ff0,pg42Ff1,pg42Ff2,pg42Ff3,pg42Ff4,pg42Ff5,pg42Ff6,pg42Ff7,pg42Ff8,pg42Ff9⟩

private noncomputable def pg42T : TablaProducto := tomaProducto% "datos/P5-42.prod"
private theorem pg42Tf0 : pg42M.w=28 := by decide +kernel
private theorem pg42Tf1 : acaba pg42M.n pg42T.t := by decide +kernel
private theorem pg42Tf2 : registro pg42M.m pg42T.inicio.cant pg42T.t pg42T.inicio.datos := by decide +kernel
private theorem pg42Tf3 : indica pg42M.m pg42T.lista pg42T.inicio.control := by decide +kernel
private theorem pg42Tf4 : carga pg42M.m pg42T.lista pg42T.t pg42T.v pg42T.completar := by decide +kernel
private theorem pg42Tf5 : buscar pg42M pg42T.b pg42T.mascara pg42T.t.a pg42T.d.x pg42T.da := by decide +kernel
private theorem pg42Tf6 : buscar pg42M pg42T.b pg42T.mascara pg42T.t.b pg42T.d.y pg42T.db := by decide +kernel
private theorem pg42Tf7 : enLetra pg42M pg42T.t pg42T.d 1 pg42T.uno := by decide +kernel
private theorem pg42Tf8 : enLetra pg42M pg42T.t pg42T.d 2 pg42T.dos := by decide +kernel
private theorem pg42Tf9 : enLetra pg42M pg42T.t pg42T.d 3 pg42T.tres := by decide +kernel
private theorem pg42Tf10 : porTres pg42M pg42T.t pg42T.v pg42T.d pg42T.separador := by decide +kernel
private theorem prodpg42T : Probada pg42M pg42T :=
  ⟨pg42Tf0,pg42Tf1,pg42Tf2,pg42Tf3,pg42Tf4,pg42Tf5,pg42Tf6,pg42Tf7,pg42Tf8,pg42Tf9,pg42Tf10⟩

private noncomputable def pg42Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-42-0.ped"
private theorem okpg42Y0 : pg42Y0.todas
    (Testigo.ver columnas pg42F.carta pg42T.inicio sinGiros) := by decide +kernel

private noncomputable def pg42Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-42-1.ped"
private theorem okpg42Y1 : pg42Y1.todas
    (Testigo.ver columnas pg42F.carta pg42T.inicio sinGiros) := by decide +kernel

private noncomputable def pg42Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-42-2.ped"
private theorem okpg42Y2 : pg42Y2.todas
    (Testigo.ver columnas pg42F.carta pg42T.inicio sinGiros) := by decide +kernel

private noncomputable def pg42Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-42-3.ped"
private theorem okpg42Y3 : pg42Y3.todas
    (Testigo.ver columnas pg42F.carta pg42T.inicio sinGiros) := by decide +kernel

noncomputable def pg42Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg42Y0) (bancoP pg42Y1)) (Coleccion.rama (bancoP pg42Y2) (bancoP pg42Y3)))

theorem pg42Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg42M A 42) :
    Acredita (Excepcion A columnas) pg42Banco := by
  have a := listapg42F.menu reglaspg42G (M:=A) h
  have u := prodpg42T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg42Y0) (aceptaP z a u (no_gira _) okpg42Y1)) (acreditar (aceptaP z a u (no_gira _) okpg42Y2) (aceptaP z a u (no_gira _) okpg42Y3)))

#print axioms pg42Verificado

end Particion592.Nucleo.Caso5
