import LocCaso10
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso10
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg16extra : Nat := tomaNumero% "datos/P10-16.extra"
noncomputable def pg16M : Mundo := presenta baseL 16 pg16extra

private noncomputable def pg16G : Grupo := tomaGrupo% "datos/P10-16.serie"
private theorem pg16Gf0 : pg16G.t.bien pg16M.n pg16M.w := by decide +kernel
private theorem pg16Gf1 : buscar pg16M pg16G.b pg16G.mascara pg16G.t.a pg16G.d.a pg16G.a := by decide +kernel
private theorem pg16Gf2 : buscar pg16M pg16G.b pg16G.mascara pg16G.t.b pg16G.d.b pg16G.l := by decide +kernel
private theorem pg16Gf3 : buscar pg16M pg16G.b pg16G.mascara pg16G.t.c pg16G.d.c pg16G.c := by decide +kernel
private theorem pg16Gf4 : enlaza pg16M pg16G.t pg16G.d 1 pg16G.u := by decide +kernel
private theorem pg16Gf5 : enlaza pg16M pg16G.t pg16G.d 2 pg16G.v := by decide +kernel
private theorem pg16Gf6 : enlaza pg16M pg16G.t pg16G.d 3 pg16G.w := by decide +kernel
private theorem reglaspg16G : Reglas pg16M pg16G :=
  ⟨pg16Gf0,pg16Gf1,pg16Gf2,pg16Gf3,pg16Gf4,pg16Gf5,pg16Gf6⟩

private noncomputable def pg16F : Placa := tomaPlaca% "datos/P10-16.placa"
private theorem pg16Ff0 : pg16F.normal := by decide +kernel
private theorem pg16Ff1 : sinLetras pg16F.n pg16F.nodos := by decide +kernel
private theorem pg16Ff2 : pg16F.giros := by decide +kernel
private theorem pg16Ff3 : seguidas pg16F.m pg16F.nodos pg16F.cola pg16F.reforzar := by decide +kernel
private theorem pg16Ff4 : presenteEn pg16F.n pg16F.nodos pg16F.pago pg16F.acierto := by decide +kernel
private theorem pg16Ff5 : presenteEn pg16F.n pg16F.nodos pg16F.falta pg16F.fallo := by decide +kernel
private theorem pg16Ff6 : buscar pg16M pg16G.b pg16G.mascara pg16F.idiomas pg16F.destinos pg16F.busqueda := by decide +kernel
private theorem pg16Ff7 : saltos pg16M pg16F.n pg16F.nodos pg16F.falta pg16F.idiomas pg16F.destinos := by decide +kernel
private theorem pg16Ff8 : bordes pg16M.n pg16F.n pg16G.t pg16F.nodos pg16F.pago pg16F.cola := by decide +kernel
private theorem pg16Ff9 : pg16F.publica := by decide +kernel
private theorem listapg16F : Lista pg16M pg16G pg16F :=
  ⟨pg16Ff0,pg16Ff1,pg16Ff2,pg16Ff3,pg16Ff4,pg16Ff5,pg16Ff6,pg16Ff7,pg16Ff8,pg16Ff9⟩

private noncomputable def pg16T : TablaProducto := tomaProducto% "datos/P10-16.prod"
private theorem pg16Tf0 : pg16M.w=28 := by decide +kernel
private theorem pg16Tf1 : acaba pg16M.n pg16T.t := by decide +kernel
private theorem pg16Tf2 : registro pg16M.m pg16T.inicio.cant pg16T.t pg16T.inicio.datos := by decide +kernel
private theorem pg16Tf3 : indica pg16M.m pg16T.lista pg16T.inicio.control := by decide +kernel
private theorem pg16Tf4 : carga pg16M.m pg16T.lista pg16T.t pg16T.v pg16T.completar := by decide +kernel
private theorem pg16Tf5 : buscar pg16M pg16T.b pg16T.mascara pg16T.t.a pg16T.d.x pg16T.da := by decide +kernel
private theorem pg16Tf6 : buscar pg16M pg16T.b pg16T.mascara pg16T.t.b pg16T.d.y pg16T.db := by decide +kernel
private theorem pg16Tf7 : enLetra pg16M pg16T.t pg16T.d 1 pg16T.uno := by decide +kernel
private theorem pg16Tf8 : enLetra pg16M pg16T.t pg16T.d 2 pg16T.dos := by decide +kernel
private theorem pg16Tf9 : enLetra pg16M pg16T.t pg16T.d 3 pg16T.tres := by decide +kernel
private theorem pg16Tf10 : porTres pg16M pg16T.t pg16T.v pg16T.d pg16T.separador := by decide +kernel
private theorem prodpg16T : Probada pg16M pg16T :=
  ⟨pg16Tf0,pg16Tf1,pg16Tf2,pg16Tf3,pg16Tf4,pg16Tf5,pg16Tf6,pg16Tf7,pg16Tf8,pg16Tf9,pg16Tf10⟩

private noncomputable def pg16Y0 : Coleccion Testigo := tomaTestigos% "datos/P10-16-0.ped"
private theorem okpg16Y0 : pg16Y0.todas
    (Testigo.ver columnas pg16F.carta pg16T.inicio sinGiros) := by decide +kernel

private noncomputable def pg16Y1 : Coleccion Testigo := tomaTestigos% "datos/P10-16-1.ped"
private theorem okpg16Y1 : pg16Y1.todas
    (Testigo.ver columnas pg16F.carta pg16T.inicio sinGiros) := by decide +kernel

private noncomputable def pg16Y2 : Coleccion Testigo := tomaTestigos% "datos/P10-16-2.ped"
private theorem okpg16Y2 : pg16Y2.todas
    (Testigo.ver columnas pg16F.carta pg16T.inicio sinGiros) := by decide +kernel

private noncomputable def pg16Y3 : Coleccion Testigo := tomaTestigos% "datos/P10-16-3.ped"
private theorem okpg16Y3 : pg16Y3.todas
    (Testigo.ver columnas pg16F.carta pg16T.inicio sinGiros) := by decide +kernel

private noncomputable def pg16Y4 : Coleccion Testigo := tomaTestigos% "datos/P10-16-4.ped"
private theorem okpg16Y4 : pg16Y4.todas
    (Testigo.ver columnas pg16F.carta pg16T.inicio sinGiros) := by decide +kernel

private noncomputable def pg16Y5 : Coleccion Testigo := tomaTestigos% "datos/P10-16-5.ped"
private theorem okpg16Y5 : pg16Y5.todas
    (Testigo.ver columnas pg16F.carta pg16T.inicio sinGiros) := by decide +kernel

noncomputable def pg16Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg16Y0) (Coleccion.rama (bancoP pg16Y1) (bancoP pg16Y2))) (Coleccion.rama (bancoP pg16Y3) (Coleccion.rama (bancoP pg16Y4) (bancoP pg16Y5))))

theorem pg16Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg16M A 16) :
    Acredita (Excepcion A columnas) pg16Banco := by
  have a := listapg16F.menu reglaspg16G (M:=A) h
  have u := prodpg16T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg16Y0) (acreditar (aceptaP z a u (no_gira _) okpg16Y1) (aceptaP z a u (no_gira _) okpg16Y2))) (acreditar (aceptaP z a u (no_gira _) okpg16Y3) (acreditar (aceptaP z a u (no_gira _) okpg16Y4) (aceptaP z a u (no_gira _) okpg16Y5))))

#print axioms pg16Verificado

end Particion592.Nucleo.Caso10
