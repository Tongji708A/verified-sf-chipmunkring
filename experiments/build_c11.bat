@echo off
setlocal
set "EXP=%~dp0"
if "%CLANG%"=="" set "CLANG=clang"
pushd "%EXP%"
"%CLANG%" -O3 -std=c11 -Wall -Wextra -Werror -D_CRT_SECURE_NO_WARNINGS "sf_chipmunkring_eval.c" -o "sf_chipmunkring_eval.exe"
if errorlevel 1 (popd & exit /b 1)
".\sf_chipmunkring_eval.exe"
popd
