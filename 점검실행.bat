@echo off
rem repo_check launcher (ASCII only - do not add Korean text here)
python "%~dp0repo_check.py" %* --open
echo.
pause
